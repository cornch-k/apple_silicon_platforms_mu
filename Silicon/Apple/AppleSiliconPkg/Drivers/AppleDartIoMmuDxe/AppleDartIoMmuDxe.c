/**
 * Copyright (c) 2024, amarioguy (AppleWOA authors).
 * 
 * Module Name:
 *     AppleDartIoMmuDxe.c
 * 
 * Abstract:
 *     Platform specific driver for Apple silicon platforms to set up the DARTs.
 *     This driver depends on 16k page allocation working as it (hopefully) should.
 * 
 * 
 * Environment:
 *     UEFI DXE (Driver Execution Environment).
 * 
 * License:
 *     SPDX-License-Identifier: (BSD-2-Clause-Patent OR MIT) AND GPL-2.0
 * 
 *     Original code basis is from the Asahi Linux project fork of u-boot, original copyright and author notices below.
 *     Copyright (C) 2021 Mark Kettenis <kettenis@openbsd.org>
 *     =Copyright (C) The Asahi Linux Contributors.
*/

//
// Major refactor consideration: should we have an "AppleDartIoMmuLib" for common DART operations, with separate drivers for different device type DART management?
// We do need to consider bringing up other DARTs if we want to be considered feature complete.
//

#include <PiDxe.h>
#include <Uefi.h>
#include <Library/BaseLib.h>
#include <Library/BaseMemoryLib.h>
#include <Library/CacheMaintenanceLib.h>
#include <Library/DebugLib.h>
#include <Library/IoLib.h>
#include <Library/MemoryAllocationLib.h>
#include <Library/UefiBootServicesTableLib.h>
#include <Library/UefiLib.h>
#include <Library/ArmLib.h>
#include <Library/PrintLib.h>
#include <Library/PcdLib.h>
#include <Library/DxeServicesLib.h>
#include <Library/DxeServicesTableLib.h>   // NWOAS EXP-5 5c: gDS->SetMemorySpaceAttributes (UC rings)
#include <Library/TimerLib.h>
#include <Library/AppleDTLib.h>

#include <Protocol/IoMmu.h>

#include <Drivers/AppleDartIoMmuDxe.h>

//
// NWOAS: compile-time gate for the DMACOV DMA-coverage instrumentation (per-16KB-page FNV
// hashing + golden binary search + periodic logging, ~162KB embedded GoldenHashes.h). Set to
// 1 to re-enable it; 0 removes it entirely at compile time (no Unmap hot-path latency, smaller
// FV image) for the 22H2 USB tests where the 25H2-derived golden set is irrelevant anyway.
//
#define NWOAS_DMACOV 0

//
// NWOAS EXP-5 §4.3 toggle: window-aware DART Map translation (see AppleDartIoMmuMapReal).
//   1 = full 5c: a per-Map host buffer that falls in the low DMA window is translated to the real
//       backing PA (mApcieBackingPa). REQUIRED for Method A, where the low window is the only
//       Conventional pool, so UEFI-boot DMA buffers allocate inside the window and must be
//       translated (identity would DMA into raw sub-4GB void -> BAR abort).
//   0 = 5c-pre: identity Map (stock behaviour), so the orchestrator can test Method-A boot-ability
//       in isolation before enabling the translation.
//
#define NWOAS_DART_WINDOW_AWARE 1

//
// NWOAS WIDE-DART (§3.2 minimal wide-DART, additive to the [0,4GB) window):
//   1 = ALSO identity-map the advertised HIGH guest RAM [phys_base, mApcieBackingPa) in the apcie
//       DART so Windows can place the xHCI DCBAA (and other common buffers) in normal high RAM.
//       The T8020-class apcie DART is 36-bit (64GB) capable (m1n1 dart8020: L0_OFF=36, L1_OFF=25,
//       L2_OFF=14, 2048 PTEs/table) -- it is NOT 32-bit-capped -- and all guest RAM (<64GB) fits in
//       TTBR0. The device presents that high PA as an IOVA and the DART identity-translates it, so no
//       fragile sub-4GB window is needed for the DCBAA. PURELY ADDITIVE: the [0,4GB) window (bootmgfw
//       low RAM), the hv map_hw alias, the MemoryInit window HOB, and the per-Map path all stay.
//   0 = original window-only behavior (A/B revert).
//
#ifndef NWOAS_WIDE_DART
#define NWOAS_WIDE_DART 1
#endif

#if NWOAS_DMACOV
#include "GoldenHashes.h"  // NWOAS DIAG: sorted golden boot.wim 16KB-page FNV hashes (embedded)
#endif

APPLE_DART_INFO DartInfo[FixedPcdGet32(PcdAppleNumDwc3Controllers) * 2];

//
// NWOAS B-2: per-mapping record so Unmap can do the post-DMA cache invalidate.
// A device-write buffer must be invalidated AFTER the DMA so the CPU reads the
// device's fresh data instead of stale/speculative cache lines.
//
typedef struct {
  VOID                   *HostAddress;
  UINTN                   NumberOfBytes;
  EDKII_IOMMU_OPERATION   Operation;
  VOID                   *Bounce;      // NWOAS EXP-5: window bounce buffer for out-of-window DMA (NULL if none)
  VOID                   *OrigHost;    // NWOAS EXP-5: caller's original out-of-window host (copy-back target)
  UINTN                   BouncePages; // NWOAS EXP-5: bounce page count (for FreeAlignedPages)
} APCIE_MAP_INFO;

#if NWOAS_DMACOV
//
// NWOAS DIAG: per-16KB-page FNV-1a hash of large device->host DMA buffers, logged in Unmap.
// Compare run-to-run (determinism) and vs a host golden of boot.wim (DMA fidelity) to localize
// the winload.efi 0xc0000221 corruption: DART-translation-corrupt vs post-DMA/RAMDisk-placement.
//
STATIC UINTN  mCovMaps  = 0;
STATIC UINTN  mNotFound = 0;
STATIC UINT8  mCov[(GOLDEN_N + 7) / 8];
STATIC UINT32 FnvPage16k (CONST UINT8 *p) {
  UINT32 h = 2166136261u;
  UINTN  i;
  for (i = 0; i < 0x4000; i++) { h = (h ^ p[i]) * 16777619u; }
  return h;
}
// Binary-search the golden set; mark the page covered, else count + log the not-found hash.
STATIC VOID CoverGoldenPage (UINT32 h) {
  INTN lo = 0, hi = (INTN)GOLDEN_N - 1;
  while (lo <= hi) {
    INTN mid = (lo + hi) / 2;
    if (mGolden[mid] == h) { mCov[mid >> 3] |= (UINT8)(1u << (mid & 7)); return; }
    if (mGolden[mid] < h) { lo = mid + 1; } else { hi = mid - 1; }
  }
  mNotFound++;
  if (mNotFound <= 32) { DEBUG ((DEBUG_ERROR, "HVLOG: DMANF #%d h=%08x\n", (UINT32)mNotFound, h)); }
}
#endif // NWOAS_DMACOV

// STATIC
// PHYSICAL_ADDRESS
// HostToDeviceAddress (
//   IN  VOID  *Address
//   )
// {
//   return (PHYSICAL_ADDRESS)(UINTN)Address;
// //   return (PHYSICAL_ADDRESS)(UINTN)Address + PcdGet64 (PcdDmaDeviceOffset);
// }

//
// Description:
//   Sets an attribute over memory that the DART manages.
//
// Return values:
//   EFI_SUCCESS - attribute is set successfully.
//

STATIC EFI_STATUS EFIAPI AppleDartIoMmuSetAttribute (
    IN EDKII_IOMMU_PROTOCOL *This, 
    IN EFI_HANDLE DeviceHandle, 
    IN VOID *Mapping, 
    IN UINT64 IoMmuAccess
    ) 
{
    //
    // Not sure of a way to do this on DART, for now, pass through the operation and return success.
    //
    return EFI_SUCCESS;
}

//
// Description:
//   Maps IOMMU managed memory so it becomes usable.
//
// Return values:
//   EFI_SUCCESS - mapped the range successfully.
//

EFI_STATUS EFIAPI AppleDartIoMmuMap(
    IN EDKII_IOMMU_PROTOCOL *This,
    IN EDKII_IOMMU_OPERATION Operation, 
    IN VOID *HostAddress, 
    IN OUT UINTN *NumberOfBytes, 
    OUT EFI_PHYSICAL_ADDRESS *DeviceAddress, 
    OUT VOID **Mapping
    )
{

    // PHYSICAL_ADDRESS PhysAddr, DmaVirtAddr;
    // unsigned long PhysSize, Off;
    // INT32 i, idx;
    // APPLE_DART_MAPPING *DartMappingInfo;
    // UINTN NumBytes = *NumberOfBytes;

    // DEBUG((DEBUG_INFO, "%a - mapping memory into IOMMU page tables, with host address 0x%p\n", __FUNCTION__, HostAddress));

    // switch(Operation) {
    //     //
    //     // Treat everything as "common buffer" for now.
    //     //
    //     case EdkiiIoMmuOperationBusMasterRead:
    //     case EdkiiIoMmuOperationBusMasterRead64:
    //     case EdkiiIoMmuOperationBusMasterWrite:
    //     case EdkiiIoMmuOperationBusMasterWrite64:
    //     case EdkiiIoMmuOperationBusMasterCommonBuffer:
    //     case EdkiiIoMmuOperationBusMasterCommonBuffer64:
    //         //
    //         // if we are in bypass mode, just return the address verbatim.
    //         //
    //         if(DartInfo->BypassMode == TRUE) {
    //             *DeviceAddress = (PHYSICAL_ADDRESS)HostAddress;
    //             *Mapping = NULL; // nothing to map
    //             return EFI_SUCCESS;
    //         }

    //         //
    //         // since the USB-A controller doesn't support bypass mode, the below code MUST work correctly.
    //         //
    //         DartMappingInfo = AllocateZeroPool(sizeof(APPLE_DART_MAPPING));
    //         DartMappingInfo->HostAddr = (PHYSICAL_ADDRESS)HostAddress;
    //         PhysAddr = ALIGN_DOWN((PHYSICAL_ADDRESS)HostAddress, DART_PAGE_SIZE);
    //         DartMappingInfo->PhysAddress = PhysAddr;
    //         Off = (PHYSICAL_ADDRESS)HostAddress - PhysAddr;
    //         DartMappingInfo->Offset = Off;
    //         PhysSize = ALIGN(NumBytes + Off, DART_PAGE_SIZE);
    //         DartMappingInfo->PhysicalSize = PhysSize;
    //         DmaVirtAddr = (PHYSICAL_ADDRESS)HostAddress;
    //         DartMappingInfo->DmaVirtualAddr = DmaVirtAddr;

    //         DartMappingInfo->NumBytes = *NumberOfBytes;

    //         idx = DmaVirtAddr / DART_PAGE_SIZE;

    //         for(i = 0; i < PhysSize / DART_PAGE_SIZE; i++) {
    //             DartInfo->L2[idx + i] = (PhysAddr >> DartInfo->Shift) | DART_L2_VALID | DART_L2_START(0LL) | DART_L2_END(~0LL);
    //             PhysAddr += DART_PAGE_SIZE;
    //         }
    //         WriteBackInvalidateDataCacheRange((VOID *)DartInfo->L2[idx], ((UINTN)DartInfo->L2[idx + i] - (UINTN)DartInfo->L2[idx]));


    //         DartInfo->TlbFlush((VOID *)DartInfo);

    //         *DeviceAddress = HostToDeviceAddress((VOID *)DmaVirtAddr + Off);
    //         DEBUG((DEBUG_INFO, "%a - device address is 0x%llx, Off = 0x%llx, DVA: 0x%llx\n", __FUNCTION__, (DmaVirtAddr + Off), Off, DmaVirtAddr));
    //         *Mapping = DartMappingInfo;
    //         break;
        
    //     default:
    //         // if we have an invalid operation, just return
    //         break;

    // }

    
    return EFI_SUCCESS;
}

//
// Description:
//   Unmaps IOMMU managed memory.
//
// Return values:
//   EFI_SUCCESS - unmapped the range successfully.
//

STATIC EFI_STATUS EFIAPI AppleDartIoMmuUnmap(IN EDKII_IOMMU_PROTOCOL *This, IN VOID *Mapping) {
    // PHYSICAL_ADDRESS DmaVirtAddr;
    // unsigned long PhysSize;
    // INT32 i, idx;
    // APPLE_DART_MAPPING *DartMappingInfo;

    // DartMappingInfo = (APPLE_DART_MAPPING *)Mapping;

    // // DEBUG((DEBUG_INFO, "%a - Unmapping memory from IOMMU page tables\n", __FUNCTION__));

    // //
    // // if we are in bypass mode, there is no conception of unmapping, we're done.
    // //
    // if(DartInfo->BypassMode == TRUE) {
    //     return EFI_SUCCESS;
    // }

    // //
    // // since USB-A controller doesn't support bypass mode, the below code MUST work correctly if that controller is on.
    // //

    // DmaVirtAddr = ALIGN_DOWN(DartMappingInfo->PhysAddress, DART_PAGE_SIZE);

    // PhysSize = (DartMappingInfo->NumBytes) + (DartMappingInfo->PhysAddress - DmaVirtAddr);
    // PhysSize = ALIGN(PhysSize, DART_PAGE_SIZE);

    // idx = DmaVirtAddr / DART_PAGE_SIZE;

    // for(i = 0; i < PhysSize / DART_PAGE_SIZE; i++) {
    //     DartInfo->L2[idx + i] = DART_L2_INVAL;
    // }

    // WriteBackInvalidateDataCacheRange((VOID *)DartInfo->L2[idx], ((UINTN)DartInfo->L2[idx + i] - (UINTN)DartInfo->L2[idx]));

    // DartInfo->TlbFlush((VOID *)DartInfo);
    // FreeAlignedPages((VOID *)DmaVirtAddr, PhysSize);

    //
    // NWOAS B-2: post-DMA cache invalidate. For a device-write buffer the device wrote
    // fresh data to RAM while the CPU may hold stale/speculative cache lines; invalidate
    // them so the CPU reads the device data. This is the decisive missing step for the
    // boot.wim corruption -> winload.efi 0xc0000221.
    //
    {
      APCIE_MAP_INFO *Info = (APCIE_MAP_INFO *)Mapping;
      if (Info == NULL) {
        return EFI_SUCCESS;  // not-ready / bypass path stored no mapping
      }
      switch (Info->Operation) {
        case EdkiiIoMmuOperationBusMasterRead:
        case EdkiiIoMmuOperationBusMasterRead64:
          break;  // device only read the buffer; CPU cache is still valid
        default:  // BusMasterWrite / BusMasterCommonBuffer (+64)
          InvalidateDataCacheRange (Info->HostAddress, Info->NumberOfBytes);
          break;
      }
#if NWOAS_DART_BOUNCE_OOW
      if (Info->Bounce != NULL) {
        // NWOAS EXP-5: this Map was bounced through a window buffer. For a device-write the (just
        // cache-invalidated) bounce now holds the device's data -> copy it back to the caller's
        // original out-of-window buffer. Device-reads need no copy-back. Then free the bounce.
        if (Info->Operation == EdkiiIoMmuOperationBusMasterWrite ||
            Info->Operation == EdkiiIoMmuOperationBusMasterWrite64) {
          CopyMem (Info->OrigHost, Info->HostAddress, Info->NumberOfBytes);
        }
        FreeAlignedPages (Info->Bounce, Info->BouncePages);
      }
#endif
#if NWOAS_DMACOV
      //
      // NWOAS DIAG: hash each 16KB page of large device-write buffers (the boot.wim reads),
      // 8 hashes per serial line: "HVLOG: DMAH s=<seq> o=<pageoffset> h0..h7".
      //
      if ((Info->Operation == EdkiiIoMmuOperationBusMasterWrite ||
           Info->Operation == EdkiiIoMmuOperationBusMasterWrite64) &&
          Info->NumberOfBytes >= 0x10000) {
        UINTN nPg = Info->NumberOfBytes / 0x4000;
        UINTN pg;
        for (pg = 0; pg < nPg; pg++) {
          CoverGoldenPage (FnvPage16k ((CONST UINT8 *)Info->HostAddress + pg * 0x4000));
        }
        mCovMaps++;
        if ((mCovMaps % 100) == 0) {
          UINTN cov = 0, gi;
          for (gi = 0; gi < GOLDEN_N; gi++) {
            if ((mCov[gi >> 3] & (1u << (gi & 7))) != 0) { cov++; }
          }
          DEBUG ((DEBUG_ERROR, "HVLOG: DMACOV covered=%d/%d notfound=%d maps=%d\n",
                  (UINT32)cov, (UINT32)GOLDEN_N, (UINT32)mNotFound, (UINT32)mCovMaps));
        }
      }
#endif // NWOAS_DMACOV
      FreePool (Info);
    }
    return EFI_SUCCESS;
}

//
// Description:
//   Allocates a DMA buffer for the IOMMU.
//
// Return values:
//   EFI_SUCCESS - allocated the buffer successfully.
//

EFI_STATUS EFIAPI AppleDartIoMmuAllocateBuffer (
    IN EDKII_IOMMU_PROTOCOL *This,
    IN EFI_ALLOCATE_TYPE Type, 
    IN EFI_MEMORY_TYPE MemoryType, 
    IN UINTN Pages, 
    IN OUT VOID **HostAddress, 
    IN UINT64 Attributes
    )
{
    // UINTN NewPages;
    // NewPages = Pages;
    // //
    // // The only valid memory types are EfiBootServicesData and EfiRuntimeServicesData.
    // // Currently copied from CoherentDmaLib, atm we're just hardcoding DART_PAGE_SIZE as alignment so it should all be good
    // //

    // //
    // // HACK: if this is needed, then because EFI is always allocating pages in increments of 4k, always map 4 times the number
    // // of pages requested, so that we always end up with 16k pages from the IOMMU perspective.
    // //
    // NewPages = 4 * Pages;
    // DEBUG((DEBUG_INFO, "%a - Allocating DMA buffer for IOMMU with %d pages\n", __FUNCTION__, NewPages));
    // if (MemoryType == EfiBootServicesData) {
    //     *HostAddress = AllocateAlignedPages (NewPages, DART_PAGE_SIZE);
    // } else if (MemoryType == EfiRuntimeServicesData) {
    //     *HostAddress = AllocateAlignedRuntimePages (NewPages, DART_PAGE_SIZE);
    // } else {
    //     return EFI_INVALID_PARAMETER;
    // }

    // DEBUG((DEBUG_INFO, "%a - HostAddress is 0x%p\n", __FUNCTION__, *HostAddress));

    // if (*HostAddress == NULL) {
    //     return EFI_OUT_OF_RESOURCES;
    // }
    return EFI_SUCCESS;
}

STATIC EFI_STATUS EFIAPI AppleDartIoMmuFreeBuffer (
    IN EDKII_IOMMU_PROTOCOL *This,
    IN UINTN Pages,
    IN VOID *HostAddress
    )
{
    // UINTN NewPages;
    // NewPages = Pages;

    // //
    // // HACK: if this is needed, then because EFI is always allocating pages in increments of 4k, always map 4 times the number
    // // of pages requested, so that we always end up with 16k pages from the IOMMU perspective.
    // //
    // NewPages = 4 * Pages;

    // // DEBUG((DEBUG_INFO, "%a - Freeing DMA buffer at 0x%p, %d pages\n", __FUNCTION__, HostAddress, NewPages));
    // if (HostAddress == NULL) {
    //     return EFI_INVALID_PARAMETER;
    // }

    // FreeAlignedPages (HostAddress, NewPages);
    return EFI_SUCCESS;
}

// ============================================================================
// NWOAS: PCIe (apcie) DART IOMMU translation for the USB-A xHCI (Fresco Logic
// FL1100). The stock driver only sets the DWC3 (USB-C) DARTs to bypass and never
// finished the PCIe path -- but PCIe DARTs do NOT support bypass, so USB-A DMA
// needs real IOVA->PA translation. We set up one shared flat page table over a
// <4GB IOVA aperture, point all three apcie DARTs' streams at it, and translate
// on Map(). Page-table format per m1n1 dart8020 / Corellium apple-dart.
// ============================================================================
#define NUM_APCIE_DARTS   3
STATIC CONST UINT64 mApcieDartBase[NUM_APCIE_DARTS] = {
  0x681008000ULL, 0x682008000ULL, 0x683008000ULL
};
STATIC UINT64  *mApcieL1        = NULL;
STATIC UINT64  *mApcieL2        = NULL;               // flat L2 covering [0, 4GB)
STATIC UINT64   mApcieIovaNext  = 0x00100000ULL;      // bump allocator, 16KB-aligned
STATIC BOOLEAN  mApcieDartReady = FALSE;

// NWOAS EXP-5 DART STATIC WINDOW fix (2026-07-10): 5-agent analysis + HW logs ruled out geometry
// (backing VERIFIED), skew, DART fault (ERR=0), WC coherence (m1n1 HCR_EL2.FWB=0 so guest WC wins,
// ring is truly uncached), and IOVA exhaustion (33% used) as the cause of the EXP-5 UEFI xHCI read
// stall. The remaining difference from the working no-EXP-5 path: EXP-5 uses the DYNAMIC per-Map
// path (bump-alloc + L2 write) 41k times with the per-Map DART TLB flush deliberately DROPPED
// (see the B-1a comment) on the assumption "fresh IOVA never reused -> no stale TLB entry" -- an
// assumption that may not hold for the Apple t8020 DART (walk/prefetch cache). FIX: install the
// SAME static full-window L2 map the EBS handler installs, but at BOOT (SetupApcieDarts), and have
// Map() return the window IPA directly for window buffers -- no per-transfer L2 write / TLB churn,
// exactly like the working no-EXP-5 static DART. 1 = static window ON (fix); 0 = prior dynamic path.
// (Set to 0: mapping the FULL 4GB IOVA to live RAM removed the unmapped-IOVA safety net, so a
//  stray device DMA during UEFI boot corrupted guest RAM -> deterministic UEFI wedge at
//  0x235200010 before bootmgfw, 3/3 on HW. Kept gated-off as reference.)
#define NWOAS_DART_STATIC_WINDOW 0
#if NWOAS_DART_STATIC_WINDOW
STATIC BOOLEAN  mApcieStaticWindow = FALSE;
#endif

// NWOAS EXP-5 DART per-Map TLB flush (2026-07-10): the canonical Asahi/m1n1 DART driver
// (m1n1 src/dart.c dart_map_flags:565) calls tlb_invalidate() after EVERY map -- the t8020 DART
// REQUIRES a TLB flush on map. Cache-cleaning the new PTE to RAM is NOT enough: the DART's own
// TLB / page-table-walk cache must be invalidated (dma_wmb + STREAM_SELECT + STREAM_COMMAND
// INVALIDATE) for the hardware to pick up the freshly written L2 entry. AppleDartIoMmuDxe dropped
// this per-Map flush for latency (the "B-1a" comment's "fresh IOVA never needs a flush" assumption
// is wrong per the canonical driver). Re-add it (gated, keeps the SAFE sparse map) to fix the EXP-5
// UEFI xHCI read stall: without the flush the DART can translate this fresh IOVA from a stale
// entry, so the FL1100's completion DMA lands at the wrong PA and the CPU never sees the event.
// 1 = per-Map DART TLB flush ON (fix); 0 = prior (dropped-flush) behavior.
#define NWOAS_DART_PERMAP_FLUSH 1

// NWOAS EXP-5 DART BOUNCE (2026-07-10): the real EXP-5 read-stall root = FL1100 HSE (controller
// memory-access error) when it DMAs to an OUT-OF-WINDOW buffer. HW proof: the HSE-triggering
// buffer (0xAE0FC8000) sits in Method A's Reserved high-RAM region [0x83D14C000,0xAE0FCC000)
// (MEMMAP type=0), NOT in the low window, so it is identity-mapped to a high PA the FL1100 cannot
// reach -> HSE -> halt. (no-EXP-5 has no such per-Map path.) FIX: for a transient (non-CommonBuffer)
// transfer whose host buffer is outside the window, allocate a WINDOW bounce buffer (Conventional,
// DART-reachable via backing), copy caller->bounce for device-reads, map the bounce, and copy
// bounce->caller on Unmap for device-writes. CommonBuffers must already be window (AllocateBuffer).
// 1 = bounce ON; 0 = prior (identity out-of-window -> HSE).
// ROOT (v30 OOW dump): the out-of-window DMA buffers are UEFI STACK locals -- the stack sits at
// [SystemMemoryTop-128KB, SystemMemoryTop) which, under Method A, is the Reserved region just below
// the window backing, so small stack DMA buffers are un-reachable by the FL1100 (HSE). v28 bounce cut
// HSE 414->7 (right direction) but "Unable to boot": suspected a short device-write leaving the
// bounce tail as garbage that Unmap copied back -> FS-metadata corruption. v31: pre-copy BOTH
// directions (below) so the bounce always mirrors the caller before the transfer.
// v31 (pre-copy both dirs) STILL failed: bounce covers all OOW buffers yet breaks enumeration
// (persistent xHCI structs on the stack need a STABLE address, not a fresh per-Map bounce). Reverted
// to 0 (v26 baseline). Real fix = relocate the UEFI stack into the window (see exp5-hse-root memory).
#define NWOAS_DART_BOUNCE_OOW 0

// NWOAS EXP-5: the per-Map "NWOAS MAP host=..." log fires thousands of times per boot -> massive
// serial traffic that slows the boot and worsens the flaky S5L-UART poll wedge (0x235200010).
// Off by default; flip to 1 only when debugging the Map path.
#define NWOAS_MAP_VERBOSE 0

//
// NWOAS Stage 3 / EXP-5: the low DMA-alias window, shared by all four consumers (hv map_hw alias /
// MemoryInitPeiLib HOB / this DART's EBS static window / DSDT _DMA). IOVA == device address
// (DSDT _TRA = 0). Declared HERE, ahead of AppleDartIoMmuMapReal, so the EXP-5 §4.3 window-aware
// per-Map translation inside that function can reference them. base + size is pinned to
// 0x100000000 (window top == 4GB) so a 32-bit device can reach the whole window.
//
#define APCIE_WIN_IOVA_BASE 0x0000000000000000ULL   // low IOVA == NWOAS_DMA_WIN_BASE (EXP-5 5c-v7: base 0x20000000 -> 0, whole sub-4GB)
// S102: 1 = guest RAM ends where the low-window backing begins (hv shrinks boot_args.mem_size);
//       0 = legacy: backing is the top APCIE_WIN_SIZE of guest RAM (aliases UEFI allocations!).
#ifndef NWOAS_WINDOW_AFTER_RAM
#define NWOAS_WINDOW_AFTER_RAM 1
#endif
#define APCIE_WIN_SIZE      0x0000000100000000ULL    // 4GB (EXP-5 5c-v7: 0xE0000000 -> 0x100000000; base+size == 0x100000000)

//
// NWOAS memory/DMA fix: low DMA-window DART backing PA, computed ONCE at DXE init from BootArgs
// (phys_base + mem_size - APCIE_WIN_SIZE) so it equals the m1n1 hv map_hw alias (pcie_emul.py) and
// the AdtParser carve-out, NOT PcdSystemMemoryBase+PcdSystemMemorySize which THIS module reads
// UNPATCHED (see the long comment at the DXE-init computation site). Cached because the
// ExitBootServices handler may run after the boot_args copy at PcdBootArgsPointer (0x840000000,
// unreserved conventional RAM) has been reclaimed by the Windows loader's RAMDisk allocations.
//
STATIC UINT64   mApcieBackingPa = 0;

#define APCIE_IOVA_END    0xF0000000ULL
#define APCIE_L2_ENTRIES  (SIZE_4GB / DART_PAGE_SIZE)               // 256K
#define APCIE_L2_BYTES    (APCIE_L2_ENTRIES * sizeof(UINT64))       // 2MB
#define APCIE_L1_ENTRIES  (APCIE_L2_BYTES / DART_PAGE_SIZE)         // 128
#define APCIE_PTE_FLAGS   0x3ULL                                    // VALID | SP_PROT_DIS
#define APCIE_PTE_SP_END  (((UINT64)0xfff) << 40)
#define APCIE_L2_PAGE(pa) (((pa) & ~(UINT64)DART_PAGE_MASK) | APCIE_PTE_FLAGS | APCIE_PTE_SP_END)

#if NWOAS_WIDE_DART
//
// NWOAS WIDE-DART geometry (T8020-class apcie DART; verified vs m1n1 dart8020.py L1_OFF=25/L2_OFF=14/
// IDX_BITS=11). The existing flat L2 (APCIE_L2_ENTRIES) covers ONLY L1[0..APCIE_L1_ENTRIES-1] =
// IOVA[0,4GB). The high-RAM identity map uses SEPARATE, freshly allocated 16KB L2 tables wired into
// the ALREADY-allocated single-page L1 (mApcieL1 holds APCIE_L1_TABLE_ENTRIES=2048 entries -> the
// full 64GB TTBR0 span), at L1 indices [phys_base>>25 .. (backing-1)>>25] (~1053..1393 on 16GB).
//
#define APCIE_L1_SHIFT         25                                   // IOVA L1 index = (iova >> 25) & 0x7FF; each L1 entry spans 32MB
#define APCIE_L2_SHIFT         14                                   // IOVA L2 index = (iova >> 14) & 0x7FF; 16KB pages
#define APCIE_L1_TABLE_ENTRIES (DART_PAGE_SIZE / sizeof(UINT64))    // 2048 entries in the 16KB L1 page (and per L2 table)
#define APCIE_LX_MASK          (APCIE_L1_TABLE_ENTRIES - 1)         // 0x7FF

STATIC UINT64  mWideDartPhysBase = 0;     // advertised guest RAM base (boot_args phys_base), low bound of the identity range
STATIC UINT64 *mWideDartL2       = NULL;   // contiguous block of high-RAM identity L2 tables (mWideDartTables * 16KB)
STATIC UINTN   mWideDartL1Lo     = 0;      // first L1 index of the high range (== phys_base >> 25)
STATIC UINTN   mWideDartL1Hi     = 0;      // last  L1 index of the high range (== (backing-1) >> 25)
STATIC UINTN   mWideDartTables   = 0;      // number of 16KB L2 tables allocated (== L1Hi - L1Lo + 1)
#endif // NWOAS_WIDE_DART

STATIC VOID ApcieDartFlushAll(VOID) {
  UINTN d;
  __asm__ volatile ("dsb sy");
  for (d = 0; d < NUM_APCIE_DARTS; d++) {
    MmioWrite32(mApcieDartBase[d] + DART_T8020_TLB_SIDMASK, 0xFFFF);
    MmioWrite32(mApcieDartBase[d] + DART_T8020_TLB_CMD, DART_T8020_TLB_CMD_FLUSH);
    while ((MmioRead32(mApcieDartBase[d] + DART_T8020_TLB_CMD) & DART_T8020_TLB_CMD_BUSY) != 0) {
      continue;
    }
  }
}

// NWOAS EXP-5 diag (2026-07-10): the FL1100 HSE-halts under EXP-5 on DMA to an OUT-OF-WINDOW
// (high-physical) buffer at ~0xAE0FC8000 (identity-mapped, unreachable). Dump the EFI memory map
// ONCE to learn what that region's Type is (Conventional=window-leak / Reserved / Runtime / etc.),
// so we fix the right thing instead of guessing again. Logs only entries near the target + high RAM.
STATIC BOOLEAN mNwoasMemMapDumped = FALSE;
STATIC VOID NwoasDumpMemMapOnce(EFI_PHYSICAL_ADDRESS Target) {
  EFI_STATUS              St;
  UINTN                   MapSize = 0, MapKey = 0, DescSize = 0, i, Count;
  UINT32                  DescVer = 0;
  EFI_MEMORY_DESCRIPTOR  *Map = NULL, *Desc;

  if (mNwoasMemMapDumped) return;
  mNwoasMemMapDumped = TRUE;

  St = gBS->GetMemoryMap(&MapSize, NULL, &MapKey, &DescSize, &DescVer);
  if (DescSize == 0) return;
  MapSize += 16 * DescSize;
  Map = AllocatePool(MapSize);
  if (Map == NULL) return;
  St = gBS->GetMemoryMap(&MapSize, Map, &MapKey, &DescSize, &DescVer);
  if (EFI_ERROR(St)) { FreePool(Map); return; }

  Count = MapSize / DescSize;
  DEBUG((DEBUG_ERROR, "HVLOG: NWOAS MEMMAP dump begin (%u entries) target=0x%lx\n", (UINT32)Count, (UINT64)Target));
  Desc = Map;
  for (i = 0; i < Count; i++) {
    EFI_PHYSICAL_ADDRESS s = Desc->PhysicalStart;
    EFI_PHYSICAL_ADDRESS e = s + LShiftU64(Desc->NumberOfPages, 12);
    BOOLEAN hit = (Target >= s && Target < e);
    if (hit || (s >= 0xA00000000ULL && s < 0xC00000000ULL)) {
      DEBUG((DEBUG_ERROR, "HVLOG: NWOAS MEMMAP type=%u start=0x%lx pages=0x%lx attr=0x%lx%s\n",
             (UINT32)Desc->Type, (UINT64)s, (UINT64)Desc->NumberOfPages, (UINT64)Desc->Attribute,
             hit ? " <== TARGET" : ""));
    }
    Desc = (EFI_MEMORY_DESCRIPTOR *)((UINT8 *)Desc + DescSize);
  }
  DEBUG((DEBUG_ERROR, "HVLOG: NWOAS MEMMAP dump end\n"));
  FreePool(Map);
}

STATIC VOID SetupApcieDarts(VOID) {
  UINTN  d, sid, i;
  UINT64 l1phys, l2phys, base;

  // NWOAS S6-D43: these tables remain the live hardware page tables after
  // ExitBootServices.  Boot-services allocations become ordinary Windows RAM
  // and D42 proved that Windows reclaimed/zeroed low-L2 entries while the DART
  // TTBR still pointed here.  Runtime allocations stay reserved in the OS
  // memory map, preserving both the low window and high identity mappings.
  mApcieL2 = AllocateAlignedRuntimePages(EFI_SIZE_TO_PAGES(APCIE_L2_BYTES), DART_PAGE_SIZE);
  mApcieL1 = AllocateAlignedRuntimePages(EFI_SIZE_TO_PAGES(DART_PAGE_SIZE), DART_PAGE_SIZE);
  if (mApcieL2 == NULL || mApcieL1 == NULL) {
    DEBUG((DEBUG_ERROR, "SetupApcieDarts: page-table allocation failed\n"));
    return;
  }
  ZeroMem(mApcieL2, APCIE_L2_BYTES);
  ZeroMem(mApcieL1, DART_PAGE_SIZE);

  //
  // ★ NWOAS EXP-5 5c ROOT-CAUSE FIX: the DART's OWN page tables (L1/L2) and the TTBR/L1 pointers
  // must be given to the DART hardware as REAL host PAs. Under Method A the DXE pool is the low
  // DMA window (an m1n1 hv map_hw ALIAS: window IPA != host PA), so mApcieL1/mApcieL2 land at
  // window IPAs. The DART hardware reads its tables via the programmed address AS A HOST PA -- so a
  // raw window-IPA TTBR/L1 makes the DART walk garbage -> every device DMA fails (xHCI USBSTS.HSE,
  // controller stays halted, Enable Slot times out; observed 5c). §4.3 only translates DATA buffer
  // addresses, NOT the DART's own structure addresses -- THIS was the gap. 5a/5b worked because the
  // tables were in identity RAM (window IPA == host PA). Translate window IPA -> backing PA here,
  // exactly as §4.3 / the EBS static window do. Backing computed locally from boot_args (mApcieBackingPa
  // may not be set yet at DART-init); non-window (identity) allocations pass through unchanged.
  //
  {
    struct boot_args *NwoasBA = (struct boot_args *)FixedPcdGet64 (PcdBootArgsPointer);
    UINT64 NwoasBacking = ((NwoasBA->phys_base >= 0x800000000ULL) && (NwoasBA->mem_size > APCIE_WIN_SIZE))
                          ? (NwoasBA->phys_base + NwoasBA->mem_size - APCIE_WIN_SIZE) : 0;
    #define NWOAS_WIN2BACK(a) \
      ( (NwoasBacking != 0 && (UINT64)(a) >= APCIE_WIN_IOVA_BASE && \
         (UINT64)(a) < APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE) \
        ? (NwoasBacking + ((UINT64)(a) - APCIE_WIN_IOVA_BASE)) : (UINT64)(a) )

    // Each L1 entry points to one 16KB chunk of the flat L2 table -- as a REAL host PA.
    l2phys = NWOAS_WIN2BACK((UINT64)(UINTN)mApcieL2);
    for (i = 0; i < APCIE_L1_ENTRIES; i++) {
      mApcieL1[i] = (l2phys & ~(UINT64)DART_PAGE_MASK) | APCIE_PTE_FLAGS;
      l2phys += DART_PAGE_SIZE;
    }
#if NWOAS_WIDE_DART
    //
    // NWOAS WIDE-DART: ALLOCATE the high-RAM identity L2 tables and WIRE the L1 pointers HERE (DXE
    // init -- allocation is legal now; the EBS callback must not allocate). The tables are zeroed so
    // the high IOVA range stays UNMAPPED during UEFI boot (nothing DMAs to high IOVA before handoff:
    // XhciDxe uses bump IOVAs < APCIE_IOVA_END, the window uses IOVA[0,4GB)); the identity PTEs are
    // filled at ExitBootServices so the map is live exactly when Windows takes over. This is fully
    // additive: it touches only L1[phys_base>>25 .. (backing-1)>>25], never the flat-L2 window L1[0..127].
    //
    if (NwoasBacking != 0) {
      mWideDartPhysBase = NwoasBA->phys_base;                       // low bound; backing already in mApcieBackingPa
      UINTN L1Lo = (UINTN)(mWideDartPhysBase >> APCIE_L1_SHIFT);
      UINTN L1Hi = (UINTN)((NwoasBacking - 1) >> APCIE_L1_SHIFT);
      if (L1Lo < APCIE_L1_ENTRIES) {
        L1Lo = APCIE_L1_ENTRIES;                                    // never overlap the flat-L2 window L1[0..127]
      }
      if (L1Hi >= APCIE_L1_TABLE_ENTRIES) {
        L1Hi = APCIE_L1_TABLE_ENTRIES - 1;                          // clamp to the 2048-entry L1 page / 64GB TTBR0 span
      }
      if (L1Hi >= L1Lo) {
        UINTN NTables = L1Hi - L1Lo + 1;
        mWideDartL2 = AllocateAlignedRuntimePages(EFI_SIZE_TO_PAGES(NTables * DART_PAGE_SIZE), DART_PAGE_SIZE);
        if (mWideDartL2 != NULL) {
          ZeroMem(mWideDartL2, NTables * DART_PAGE_SIZE);           // all-invalid until the EBS identity fill
          UINT64 t2phys = NWOAS_WIN2BACK((UINT64)(UINTN)mWideDartL2);  // real host PA of the table block (passthrough when >4GB)
          for (UINTN li = L1Lo; li <= L1Hi; li++) {
            mApcieL1[li] = (t2phys & ~(UINT64)DART_PAGE_MASK) | APCIE_PTE_FLAGS;
            t2phys += DART_PAGE_SIZE;
          }
          // Flush the freshly zeroed tables to the RAM the DART reads (the L1 page itself is flushed by
          // the WriteBackInvalidate below, which covers all 2048 entries including the ones set here).
          WriteBackInvalidateDataCacheRange((VOID *)mWideDartL2, NTables * DART_PAGE_SIZE);
          mWideDartL1Lo   = L1Lo;
          mWideDartL1Hi   = L1Hi;
          mWideDartTables = NTables;
          DEBUG((DEBUG_ERROR, "HVLOG: NWOAS WIDE-DART reserved L1[%u..%u] tables=%u l2base=0x%lx phys_base=0x%lx backing=0x%lx\n",
                 (UINT32)L1Lo, (UINT32)L1Hi, (UINT32)NTables, (UINT64)(UINTN)mWideDartL2, mWideDartPhysBase, NwoasBacking));
        } else {
          DEBUG((DEBUG_ERROR, "HVLOG: NWOAS WIDE-DART L2 alloc FAILED (%u tables) -- wide map disabled, window-only\n",
                 (UINT32)NTables));
        }
      } else {
        DEBUG((DEBUG_ERROR, "HVLOG: NWOAS WIDE-DART empty high range (L1Lo=%u L1Hi=%u) -- skipped\n",
               (UINT32)L1Lo, (UINT32)L1Hi));
      }
    }
#endif // NWOAS_WIDE_DART
#if NWOAS_DART_STATIC_WINDOW
    // NWOAS EXP-5 fix: pre-fill the flat L2 with the STATIC full-window map NOW (boot), the same
    // IOVA[0,4GB) -> backing[0,4GB) map the EBS handler installs at ExitBootServices. Then the
    // UEFI xHCI read uses a static DART (like the working no-EXP-5 path) and Map() returns the
    // window IPA directly -- no dynamic per-Map L2 write / TLB churn -> no stale-translation loss.
    // Only installs when the low DMA window is real (Method A boot: NwoasBacking != 0).
    if (NwoasBacking != 0) {
      UINTN Bi  = (UINTN)(APCIE_WIN_IOVA_BASE / DART_PAGE_SIZE);
      UINTN Cnt = (UINTN)(APCIE_WIN_SIZE / DART_PAGE_SIZE);
      UINTN k;
      for (k = 0; k < Cnt; k++) {
        mApcieL2[Bi + k] = APCIE_L2_PAGE(NwoasBacking + (UINT64)k * DART_PAGE_SIZE);
      }
      mApcieStaticWindow = TRUE;
      DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS DART BOOT static window IOVA 0x%lx..0x%lx -> backing 0x%lx (%u entries)\n",
              APCIE_WIN_IOVA_BASE, APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE, NwoasBacking, (UINT32)Cnt));
    }
#endif
    // Flush the CPU's writes (done via the window-IPA alias) out to the backing RAM the DART reads.
    WriteBackInvalidateDataCacheRange((VOID *)mApcieL1, DART_PAGE_SIZE);
    WriteBackInvalidateDataCacheRange((VOID *)mApcieL2, APCIE_L2_BYTES);

    l1phys = NWOAS_WIN2BACK((UINT64)(UINTN)mApcieL1);   // TTBR gets the backing PA, not the window IPA
    DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS DART tables backing=0x%lx L1 ipa=0x%lx->phys=0x%lx L2 ipa=0x%lx->phys=0x%lx\n",
            NwoasBacking, (UINT64)(UINTN)mApcieL1, l1phys, (UINT64)(UINTN)mApcieL2, NWOAS_WIN2BACK((UINT64)(UINTN)mApcieL2)));
    #undef NWOAS_WIN2BACK
  }
  for (d = 0; d < NUM_APCIE_DARTS; d++) {
    base = mApcieDartBase[d];
    for (sid = 0; sid < 16; sid++) {
      MmioWrite32(base + DART_T8020_TCR_BASE + 4 * sid, 0);
    }
    for (sid = 0; sid < 16; sid++) {
      for (i = 0; i < 4; i++) {
        MmioWrite32(base + DART_T8020_TTBR_BASE + 16 * sid + 4 * i, 0);
      }
    }
    // <4GB IOVA -> only TTBR[sid][0] is used; point it at the shared L1.
    for (sid = 0; sid < 16; sid++) {
      MmioWrite32(base + DART_T8020_TTBR_BASE + 16 * sid,
                  (UINT32)((l1phys >> DART_TTBR_SHIFT) | DART_T8020_TTBR_VALID));
    }
    MmioWrite32(base + DART_T8020_SID_ENABLE, 0xFFFF);
    for (sid = 0; sid < 16; sid++) {
      MmioWrite32(base + DART_T8020_TCR_BASE + 4 * sid, DART_T8020_TCR_TRANSLATE_ENABLE);
    }
  }
  ApcieDartFlushAll();
  mApcieDartReady = TRUE;
  DEBUG((DEBUG_ERROR, "HVLOG: SetupApcieDarts DONE ready=1 runtime-reserved=1 L1=0x%llx L2=0x%llx\n",
         l1phys, (UINT64)(UINTN)mApcieL2));
}

STATIC EFI_STATUS EFIAPI AppleDartIoMmuMapReal(
    IN EDKII_IOMMU_PROTOCOL *This,
    IN EDKII_IOMMU_OPERATION Operation,
    IN VOID *HostAddress,
    IN OUT UINTN *NumberOfBytes,
    OUT EFI_PHYSICAL_ADDRESS *DeviceAddress,
    OUT VOID **Mapping
    )
{
  UINT64 Host, Pa, Off, Iova;
  UINTN  Size, NumPages, i, BaseIdx;
  STATIC BOOLEAN sFirstMap = TRUE;

  if (sFirstMap) {
    sFirstMap = FALSE;
    DEBUG((DEBUG_ERROR, "HVLOG: DartMap FIRST ready=%d Host=0x%llx bytes=0x%llx op=%d\n",
           mApcieDartReady, (UINT64)(UINTN)HostAddress, (UINT64)*NumberOfBytes, Operation));
  }

  if (!mApcieDartReady) {
    *DeviceAddress = (EFI_PHYSICAL_ADDRESS)(UINTN)HostAddress;
    *Mapping = NULL;
    return EFI_SUCCESS;
  }

  //
  // NWOAS B-0: on every Map, sample the 3 apcie DART error-status registers. If a prior
  // transfer's DMA faulted in the DART, ERR is sticky (W1C); we catch + log + clear it here.
  // This is the decisive eval signal on the USB-bulk-stall frontier: DART ERR set (with an
  // IOVA in the failing transfer's range) => DMA/DART fault; ERR clear => DART innocent, the
  // stall is an FL1100/USB bulk-IN data-stage wedge (fix xHCI-side, not the IOMMU).
  //
  {
    UINTN  d;
    UINT32 Err;
    for (d = 0; d < NUM_APCIE_DARTS; d++) {
      Err = MmioRead32(mApcieDartBase[d] + DART_T8020_ERROR);
      // Only a REAL fault sets the FLAG bit (bit31). The idle status register reads a constant
      // non-zero value (e.g. 0x0F000400) with FLAG clear — do NOT log that (it would flood the
      // serial and slow the boot). Log + clear only when FLAG is set.
      if ((Err & 0x80000000U) != 0) {
        UINT32 Lo = MmioRead32(mApcieDartBase[d] + DART_T8020_ERROR_ADDR_LO);
        UINT32 Hi = MmioRead32(mApcieDartBase[d] + DART_T8020_ERROR_ADDR_HI);
        DEBUG((DEBUG_ERROR, "HVLOG: DART%d ERR=0x%08x IOVA=0x%x%08x\n", (UINT32)d, Err, Hi, Lo));
        MmioWrite32(mApcieDartBase[d] + DART_T8020_ERROR, Err);
      }
    }
  }

  Host = (UINT64)(UINTN)HostAddress;
#if NWOAS_DART_BOUNCE_OOW
  //
  // NWOAS EXP-5 fix: if the caller's buffer is OUTSIDE the low window (a Reserved/high-RAM address the
  // FL1100 cannot reach -> HSE), transparently bounce it through a WINDOW buffer that the DART maps to
  // the backing RAM. CommonBuffers are excluded (they are shared and must already be window-allocated
  // via AllocateBuffer). The redirect below makes all downstream translate/cache/DeviceAddress logic
  // operate on the bounce; Unmap copies the bounce back to the caller for device-writes and frees it.
  //
  VOID  *NwoasBounce   = NULL;
  VOID  *NwoasOrigHost = HostAddress;
  UINTN  NwoasBncPages = 0;
  {
    UINT64  HB       = Host & ~(UINT64)DART_PAGE_MASK;
    BOOLEAN InWin    = (HB >= APCIE_WIN_IOVA_BASE) && (HB < APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE);
    BOOLEAN IsCommon = (Operation == EdkiiIoMmuOperationBusMasterCommonBuffer ||
                        Operation == EdkiiIoMmuOperationBusMasterCommonBuffer64);
    if (mApcieDartReady && (mApcieBackingPa != 0) && !InWin && !IsCommon) {
      UINT64 Boff = Host - HB;
      NwoasBncPages = (UINTN)((Boff + (UINT64)*NumberOfBytes + DART_PAGE_MASK) / DART_PAGE_SIZE);
      NwoasBounce   = AllocateAlignedPages (NwoasBncPages, DART_PAGE_SIZE);
      if (NwoasBounce != NULL) {
        UINT64 BB = (UINT64)(UINTN)NwoasBounce;
        if (BB < APCIE_WIN_IOVA_BASE || BB >= APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE) {
          FreeAlignedPages (NwoasBounce, NwoasBncPages);   // bounce itself not in window -> useless
          NwoasBounce = NULL;
          DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS BOUNCE alloc out-of-window 0x%lx -- skip\n", BB));
        } else {
          VOID *Bh = (VOID *)((UINT8 *)NwoasBounce + Boff);
          // Mirror the caller's current bytes into the bounce for BOTH directions: device-reads need
          // the payload; device-writes need it too so a short/partial device write leaves the un-written
          // tail equal to the caller's original (Unmap copies the whole bounce back) -- otherwise the
          // tail would be garbage and corrupt e.g. FS-metadata reads into small stack buffers.
          CopyMem (Bh, NwoasOrigHost, *NumberOfBytes);
          HostAddress = Bh;                 // redirect translate/cache/DeviceAddr to the DART-reachable bounce
          Host        = (UINT64)(UINTN)Bh;
        }
      }
    }
  }
#endif
#if NWOAS_DART_WINDOW_AWARE
  //
  // NWOAS EXP-5 §4.3 (REQUIRED prerequisite for Method A): when this Map's host buffer falls in the
  // low DMA window, translate to the real backing PA (== hv map_hw alias == the EBS static window)
  // instead of identity. Under Method A the window is the ONLY Conventional pool, so UEFI-boot DMA
  // buffers (e.g. XhciDxe reading boot.wim) allocate INSIDE the window; without this the DART would
  // map a raw sub-4GB void IPA and the device would DMA into nothing -> BAR abort / corruption.
  // mApcieBackingPa is DXE-init-computed from boot_args, the same value the EBS static window uses,
  // so boot-time (per-Map) and Windows-time (static) translations resolve to the same physical RAM.
  //
  {
    UINT64 HostBase = Host & ~(UINT64)DART_PAGE_MASK;
    if ((HostBase >= APCIE_WIN_IOVA_BASE) &&
        (HostBase <  APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE)) {
      Pa = mApcieBackingPa + (HostBase - APCIE_WIN_IOVA_BASE);   // window IPA -> real backing PA
    } else {
      Pa = HostBase;                                             // high RAM: identity (unchanged)
      NwoasDumpMemMapOnce(HostBase);   // NWOAS diag: what IS this out-of-window buffer? (HSE root)
      {
        // NWOAS diag: dump the out-of-window (HSE-triggering) buffer's first 32 bytes + size + op ONCE,
        // to identify what it is (USB descriptor / xHCI context / disk data) and hence who allocates it.
        STATIC BOOLEAN NwoasOowLogged = FALSE;
        if (!NwoasOowLogged) {
          CONST UINT64 *W = (CONST UINT64 *)(UINTN)(Host & ~7ULL);
          NwoasOowLogged = TRUE;
          DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS OOW host=0x%lx bytes=0x%lx op=%u w0=0x%lx w1=0x%lx w2=0x%lx w3=0x%lx\n",
                  (UINT64)Host, (UINT64)*NumberOfBytes, (UINT32)Operation, W[0], W[1], W[2], W[3]));
        }
      }
    }
    Off = Host - HostBase;
  }
#else
  // NWOAS EXP-5 5c-pre: window-aware translation OFF (identity Map), to isolate Method-A boot-ability.
  Pa   = Host & ~(UINT64)DART_PAGE_MASK;
  Off  = Host - Pa;
#endif
  Size = *NumberOfBytes + (UINTN)Off;
  NumPages = (Size + DART_PAGE_MASK) / DART_PAGE_SIZE;

#if NWOAS_DART_STATIC_WINDOW
  if (mApcieStaticWindow &&
      ((Host & ~(UINT64)DART_PAGE_MASK) >= APCIE_WIN_IOVA_BASE) &&
      ((Host & ~(UINT64)DART_PAGE_MASK) <  APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE)) {
    // NWOAS EXP-5 fix: the boot-installed static full-window map already maps IOVA(windowIPA)->backing.
    // Device address == window IPA (DSDT _TRA=0) -> *DeviceAddress = Iova+Off = HostAddress. Skip the
    // dynamic bump-alloc + L2 write + (dropped) TLB flush entirely -> no stale DART translation, so the
    // FL1100's completion write lands where the CPU polls (matches the working no-EXP-5 static DART).
    Iova = Host & ~(UINT64)DART_PAGE_MASK;
  } else
#endif
  {
    if ((mApcieIovaNext + (UINT64)NumPages * DART_PAGE_SIZE) > APCIE_IOVA_END) {
      DEBUG((DEBUG_ERROR, "AppleDartIoMmuMapReal: IOVA aperture exhausted\n"));
      return EFI_OUT_OF_RESOURCES;
    }
    Iova = mApcieIovaNext;
    mApcieIovaNext += (UINT64)NumPages * DART_PAGE_SIZE;

    BaseIdx = (UINTN)(Iova / DART_PAGE_SIZE);
    for (i = 0; i < NumPages; i++) {
      mApcieL2[BaseIdx + i] = APCIE_L2_PAGE(Pa + (UINT64)i * DART_PAGE_SIZE);
      WriteBackInvalidateDataCacheRange((VOID *)&mApcieL2[BaseIdx + i], sizeof(UINT64));
    }
#if NWOAS_DART_PERMAP_FLUSH
    // NWOAS EXP-5 fix: invalidate the DART TLB so the hardware picks up the L2 PTE we just wrote,
    // exactly as the canonical Asahi/m1n1 driver does after every dart_map_flags (src/dart.c:565).
    // The WriteBackInvalidateDataCacheRange above only guarantees the PTE is in RAM; the DART's own
    // TLB/walk cache still needs this invalidate. ApcieDartFlushAll = dma-barrier + all-SID INVALIDATE
    // on all 3 apcie DARTs + BUSY-poll (same op the T8020 STREAM_COMMAND path performs).
    ApcieDartFlushAll();
#endif
  }
  //
  // NWOAS B-1a: NO per-Map DART TLB flush. The IOVA is freshly bump-allocated and never
  // reused, so the DART TLB holds no stale entry for it; the L2 write + cache-clean above are
  // sufficient for a TLB-miss walk to see the new mapping. Under the hv every DART register
  // access is a synchronous trap-emulate, so a per-Map flush (SIDMASK+CMD writes + a BUSY
  // poll x3 DARTs) was ~tens of emulated MMIO ops per transfer buffer — a large latency that
  // can push a bulk transfer past its timeout. Dropping it is both correct and much faster.
  //

  //
  // NWOAS B-2: DMA data-buffer cache maintenance. The M1 apcie DART path is not cache-
  // coherent for the EL1 guest under m1n1's EL2 stage-2 (Asahi bare-metal's pcie0
  // dma-coherent does not carry into the guest S2). Without this the CPU reads stale
  // cache lines instead of the device's DMA'd data -> a few corrupted bytes in the 707MB
  // boot.wim -> winload.efi STATUS_IMAGE_CHECKSUM_MISMATCH (0xc0000221). Clean before a
  // device-read; clean+invalidate before a device-write (drop dirty lines); the post-DMA
  // invalidate for a device-write happens in Unmap.
  //
  switch (Operation) {
    case EdkiiIoMmuOperationBusMasterRead:
    case EdkiiIoMmuOperationBusMasterRead64:
      WriteBackDataCacheRange (HostAddress, *NumberOfBytes);
      break;
    default:  // BusMasterWrite / BusMasterCommonBuffer (+64)
      WriteBackInvalidateDataCacheRange (HostAddress, *NumberOfBytes);
      break;
  }

  {
    APCIE_MAP_INFO *Info = AllocatePool (sizeof (APCIE_MAP_INFO));
    if (Info != NULL) {
      Info->HostAddress   = HostAddress;
      Info->NumberOfBytes = *NumberOfBytes;
      Info->Operation     = Operation;
#if NWOAS_DART_BOUNCE_OOW
      Info->Bounce        = NwoasBounce;
      Info->OrigHost      = NwoasOrigHost;
      Info->BouncePages   = NwoasBncPages;
#else
      Info->Bounce        = NULL;
      Info->OrigHost      = NULL;
      Info->BouncePages   = 0;
#endif
    }
    *Mapping = Info;
  }

  *DeviceAddress = (EFI_PHYSICAL_ADDRESS)(Iova + Off);
  // NWOAS EXP-5 5c diagnostic: log every DART Map so we can see how XhciDxe's rings (CMD/EVENT/
  // DCBAA) are mapped under Method A -- host buffer (window IPA), the device IOVA handed back, the
  // backing PA it resolves to, the op, and size. Enable-Slot times out under Method A, so this
  // shows whether the ring IOVA/PA are sensible (and whether they collide with the static window).
#if NWOAS_MAP_VERBOSE
  DEBUG((DEBUG_ERROR, "HVLOG: NWOAS MAP host=0x%lx dev(iova+off)=0x%lx pa=0x%lx op=%u np=%u\n",
         (UINT64)(UINTN)HostAddress, (UINT64)*DeviceAddress, (UINT64)Pa,
         (UINT32)Operation, (UINT32)NumPages));
#endif
  return EFI_SUCCESS;
}

STATIC EFI_STATUS EFIAPI AppleDartIoMmuAllocateBufferReal(
    IN EDKII_IOMMU_PROTOCOL *This,
    IN EFI_ALLOCATE_TYPE Type,
    IN EFI_MEMORY_TYPE MemoryType,
    IN UINTN Pages,
    IN OUT VOID **HostAddress,
    IN UINT64 Attributes
    )
{
  VOID *Buf;
  if (MemoryType == EfiRuntimeServicesData) {
    Buf = AllocateAlignedRuntimePages(Pages, DART_PAGE_SIZE);
  } else {
    Buf = AllocateAlignedPages(Pages, DART_PAGE_SIZE);
  }
  if (Buf == NULL) {
    return EFI_OUT_OF_RESOURCES;
  }
  //
  // NWOAS EXP-5 5c (non-coherent DMA fix): this IOMMU AllocateBuffer path serves ONLY xHCI COMMON
  // buffers (DCBAA / command ring / event ring / device contexts) -- NOT bulk data (boot.wim uses
  // BusMasterRead/Write with Map/Unmap coherence). Under Method A those rings live in the low DMA
  // window (an m1n1 hv map_hw alias), and the apcie DART DMA is NOT cache-coherent for the EL1 guest
  // under the EL2 stage-2 (AppleDartIoMmuMapReal B-2). For a POLLED event ring (mapped once, never
  // Unmapped) the one-shot Map cache-clean is not enough: the CPU polls STALE cache and never sees
  // the device's completion event -> "Enable Slot: Time out" (observed exp5c-v3, DART ERR=0 so the
  // device DMA itself succeeds). Mapping these ring buffers uncacheable makes CPU polls hit RAM
  // directly -> coherent. hv map_hw uses PTE_MEMATTR_UNCHANGED, so the stage-1 UC set here is the
  // effective type. Rings are tiny, so the UC cost is negligible; bulk data stays cacheable.
  {
    // EFI_MEMORY_UC is Unsupported on this window (GCD capabilities from the MemoryInitPeiLib
    // resource attributes include WRITE_COMBINEABLE/WRITE_THROUGH/WRITE_BACK but NOT UNCACHEABLE).
    // EFI_MEMORY_WC (write-combining = non-cacheable Normal) IS in the capabilities and makes reads
    // uncached -> the CPU's event-ring poll hits RAM instead of stale cache.
    EFI_STATUS AttrStatus = gDS->SetMemorySpaceAttributes (
                              (EFI_PHYSICAL_ADDRESS)(UINTN)Buf,
                              EFI_PAGES_TO_SIZE (Pages),
                              EFI_MEMORY_WC
                              );
    if (EFI_ERROR (AttrStatus)) {
      // Non-fatal: keep the (cacheable) buffer rather than failing the allocation; log so a run
      // that still times out points here.
      DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS AllocBuffer WC set FAILED %r @0x%lx pages=%u (cacheable, may be stale)\n",
              AttrStatus, (UINT64)(UINTN)Buf, (UINT32)Pages));
    } else {
      DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS AllocBuffer WC @0x%lx pages=%u (ring buffer non-cacheable for DMA coherence)\n",
              (UINT64)(UINTN)Buf, (UINT32)Pages));
    }
  }
  *HostAddress = Buf;
  return EFI_SUCCESS;
}

EDKII_IOMMU_PROTOCOL mAppleDartIoMmuProtocol = {
    EDKII_IOMMU_PROTOCOL_REVISION,
    AppleDartIoMmuSetAttribute,
    AppleDartIoMmuMapReal,
    AppleDartIoMmuUnmap,
    AppleDartIoMmuAllocateBufferReal,
    AppleDartIoMmuFreeBuffer,
};

STATIC VOID AppleDartT8020TlbFlush(VOID *DartInformation) {

    APPLE_DART_INFO *DartInfoStruct = (APPLE_DART_INFO *)DartInformation;
    __asm__("dsb sy");
    //SpeculationBarrier();
    MmioWrite32(DartInfoStruct->BaseAddress + DART_T8020_TLB_SIDMASK, DART_ALL_STREAMS(DartInfoStruct));
    MmioWrite32(DartInfoStruct->BaseAddress + DART_T8020_TLB_CMD, DART_T8020_TLB_CMD_FLUSH);
    while((MmioRead32(DartInfoStruct->BaseAddress + DART_T8020_TLB_CMD) & DART_T8020_TLB_CMD_BUSY) != 0) {
        continue;
    }
}

STATIC VOID AppleDartT8110TlbFlush(VOID *DartInformation) {
    APPLE_DART_INFO *DartInfoStruct = (APPLE_DART_INFO *)DartInformation;
    __asm__("dsb sy");
    MmioWrite32(DartInfoStruct->BaseAddress + DART_T8110_TLB_CMD_FLUSH_ALL, DART_T8110_TLB_CMD_FLUSH_ALL);
    while((MmioRead32(DartInfoStruct->BaseAddress + DART_T8110_TLB_CMD)) & DART_T8110_TLB_CMD_BUSY) {
        continue;
    }
}

// ============================================================================
// NWOAS Stage 3 (platform-xHCI handoff): at ExitBootServices, convert the apcie
// DART translation from UEFI's per-Map() bump allocations to ONE STATIC OFFSET
// WINDOW:
//     IOVA [0x00000000, 0xF0000000)  ->  PA [0x8_0000_0000, 0x8_F000_0000)
// This matches the _DMA declaration on the SCB0 container (XHC0 PNP0D10 platform
// device) in DSDT: Windows has no Apple DART driver, but it DOES honor _DMA on an
// ACPI-enumerated device's container -- it computes device-visible addresses as
// (CPU PA - 0x800000000) and bounce-buffers anything outside the window into it
// (RPi4 ships exactly this pattern for its 3GB xHCI DMA limit). The DART then
// translates those device addresses back to PA. PCIe DARTs have no bypass mode
// and only a 32-bit IOVA, so a full-RAM identity map is impossible -- a declared
// window + _DMA is the only architecture that works without a Windows DART driver.
//
// EBS-callback rules respected: NO memory allocation, NO protocol use; only
// writes into the already-allocated flat L2, cache maintenance, and MMIO.
//
// Order matters:
//   1) HALT the xHCI first: UEFI-era rings hold old bump-allocator IOVAs; after
//      the remap those would resolve into PA 0x800000000+ (m1n1/EL2 lives just
//      above there) and a stale DMA write could scribble on the hypervisor.
//   2) Rewrite + clean the L2, TLB-flush all three port DARTs.
//   3) Force the leaf + bridge COMMAND registers on (MEM+BM, INTx enabled):
//      the PCI root is hidden from Windows (PCI0._STA=0) so pci.sys will never
//      enable decode itself; the platform XHC0 needs the path pre-enabled.
// ============================================================================
// APCIE_WIN_IOVA_BASE / APCIE_WIN_SIZE were moved UP to the top static block (the EXP-5 §4.3
// window-aware Map translation, which precedes this section, needs them). backing PA =
// RAM top - APCIE_WIN_SIZE, computed once at DXE init into mApcieBackingPa (also moved up).
#define APCIE_ECAM_BASE     0x690000000ULL
#define FL1100_XHCI_BAR_CPU 0x6C0000000ULL

STATIC EFI_EVENT mApcieEbsEvent = NULL;

// mApcieBackingPa (the low DMA-window DART backing PA, computed at DXE init) is now declared UP in
// the top static block so the EXP-5 §4.3 window-aware per-Map translation can reference it.

STATIC BOOLEAN mApcieWindowDone = FALSE;
STATIC VOID EFIAPI ApcieDartExitBootServicesHandler(IN EFI_EVENT Event, IN VOID *Context) {
  UINTN  i;

  // Run once. (Isolation run showed this event fires many times -- ExitBootServices retries
  // during Windows loader memory-map churn -- and we must not re-touch hardware each time.)
  // mApcieBackingPa==0 defense-in-depth: DXE init always sets it non-zero (computed or PCD
  // fallback) before this handler is even registered, so 0 is unreachable via normal flow --
  // but if a future refactor moved the compute, skipping the window install (leaving the DART
  // unmapped) is far safer than programming a PTE that translates the low window onto PA 0.
  if (mApcieWindowDone || !mApcieDartReady || mApcieL2 == NULL || mApcieBackingPa == 0) {
    return;
  }
  mApcieWindowDone = TRUE;

  // NWOAS Stage 3 FIX: the xHCI-halt step (reading the FL1100 BAR 0x6C0000000 here) was
  // REMOVED -- at ExitBootServices that BAR read raised an L2C data abort (FAR=0x6C0000000)
  // that blocked the kernel handoff (isolation: DSDT+no-op-hook boots, DSDT+full-hook did
  // not, abort FAR == this BAR). Windows' XHC0 driver issues HCRST on start, so stale UEFI
  // rings are cleared there; the controller is already idle, so no rogue DMA in the gap.
  // Do NOT touch the FL1100 BAR in this handler.

  // (1) Rewrite the flat L2: map IOVA [APCIE_WIN_IOVA_BASE, +APCIE_WIN_SIZE) to the aliased-RAM
  //     backing (top APCIE_WIN_SIZE of RAM). This is the SAME physical range the m1n1 hv aliases
  //     to the low IPA window and that the memory-map excludes from advertised RAM (EarlySetup
  //     subtracts APCIE_WIN_SIZE from PcdSystemMemorySize so MemoryInitPeiLib advertises RAM only
  //     up to this backing base; the ReserveMemoryRegion punch is intentionally disabled). IOVA ==
  //     device address (DSDT _DMA _TRA=0). All other IOVA entries stay unmapped.
  {
    // NWOAS memory/DMA fix: use the BootArgs-derived backing computed at DXE init, NOT
    // PcdSystemMemoryBase+PcdSystemMemorySize. Those two PCDs are PcdsPatchableInModule, i.e. each
    // linked module carries its OWN copy: PrePi/ModuleEntryPoint.S passes the addresses of PrePi's
    // copies to EarlySetup(), which patches them to (phys_base, mem_size-0x20000000); PrePi's
    // MemoryInitPeiLib then advertises RAM only up to phys_base+mem_size-0x20000000 and carves the
    // top 512MB slice out. But THIS driver is a separate module whose copies stay at the static
    // defaults (0x800000000 + 0x200000000 = 0xa00000000). 0xa00000000 is inside the RAM handed to
    // Windows -- a LIVE page, not the carved backing slice -- so the old PcdGet64 sum made the xHCI
    // DART translate the low IPA window onto live Windows RAM while the hv aliased that same window
    // onto phys_base+mem_size-0x20000000: the DMA-corruption root cause. mApcieBackingPa was computed
    // at DXE init as phys_base+mem_size-APCIE_WIN_SIZE, matching the hv map_hw alias (pcie_emul.py)
    // and the AdtParser invariant (the four consumers: hv alias / MemoryInitPeiLib HOB / this DART
    // window / DSDT _DMA all point at the same carved backing PA).
    UINT64 Backing = mApcieBackingPa;
    UINTN  BaseIdx = (UINTN)(APCIE_WIN_IOVA_BASE / DART_PAGE_SIZE);
    UINTN  Count   = (UINTN)(APCIE_WIN_SIZE / DART_PAGE_SIZE);
    for (i = 0; i < APCIE_L2_ENTRIES; i++) {
      mApcieL2[i] = 0;
    }
    for (i = 0; i < Count; i++) {
      mApcieL2[BaseIdx + i] = APCIE_L2_PAGE(Backing + (UINT64)i * DART_PAGE_SIZE);
    }
    DEBUG ((DEBUG_ERROR, "HVLOG: NWOAS DART IOVA 0x%lx..0x%lx -> backing PA 0x%lx\n",
            APCIE_WIN_IOVA_BASE, APCIE_WIN_IOVA_BASE + APCIE_WIN_SIZE, Backing));
  }
#if NWOAS_WIDE_DART
  //
  // NWOAS WIDE-DART: fill the high-RAM IDENTITY PTEs (IOVA == PA) into the L2 tables reserved at DXE
  // init, for every 16KB page in the advertised high guest RAM [phys_base, mApcieBackingPa). Windows'
  // usbxhci places the DCBAA in this high RAM and programs DCBAAP with the PA; the FL1100 presents that
  // PA as an IOVA and the DART identity-translates it. EBS-legal: writes into ALREADY-allocated tables
  // only, no allocation / no protocol use. The window map above (flat L2, L1[0..127]) is untouched;
  // these high L1 entries [mWideDartL1Lo..mWideDartL1Hi] were wired at DXE init and are not re-zeroed.
  //
  if ((mWideDartL2 != NULL) && (mWideDartPhysBase != 0) && (mApcieBackingPa > mWideDartPhysBase)) {
    UINT64 Pa;
    UINTN  Filled = 0;
    for (Pa = mWideDartPhysBase; Pa < mApcieBackingPa; Pa += DART_PAGE_SIZE) {
      UINTN Li    = (UINTN)((Pa >> APCIE_L1_SHIFT) & APCIE_LX_MASK);
      UINTN L2Idx = (UINTN)((Pa >> APCIE_L2_SHIFT) & APCIE_LX_MASK);
      if ((Li < mWideDartL1Lo) || (Li > mWideDartL1Hi)) {
        continue;   // outside the reserved tables (defensive; range was clamped at DXE init)
      }
      mWideDartL2[(Li - mWideDartL1Lo) * APCIE_L1_TABLE_ENTRIES + L2Idx] = APCIE_L2_PAGE(Pa);
      Filled++;
    }
    WriteBackInvalidateDataCacheRange((VOID *)mWideDartL2, mWideDartTables * DART_PAGE_SIZE);
    DEBUG((DEBUG_ERROR, "HVLOG: NWOAS WIDE-DART identity [0x%lx..0x%lx] L1[%u..%u] tables=%u ptes=%u\n",
           mWideDartPhysBase, mApcieBackingPa, (UINT32)mWideDartL1Lo, (UINT32)mWideDartL1Hi,
           (UINT32)mWideDartTables, (UINT32)Filled));
  } else {
    DEBUG((DEBUG_ERROR, "HVLOG: NWOAS WIDE-DART skip (l2=%p physbase=0x%lx backing=0x%lx)\n",
           mWideDartL2, mWideDartPhysBase, mApcieBackingPa));
  }
#endif // NWOAS_WIDE_DART
  WriteBackInvalidateDataCacheRange((VOID *)mApcieL2, APCIE_L2_BYTES);
  ApcieDartFlushAll();

  // (2) Pre-enable decode on the (Windows-hidden) PCI path: bridges bus0 dev0/1/2
  //     and the FL1100 leaf bus2 dev0. CMD is 16-bit at +4 (avoid W1C on STATUS).
  //     ECAM (0x690...) only -- NOT the device BAR -- so no L2C fault here.
  MmioOr16(APCIE_ECAM_BASE + (0ULL << 15) + 4, 0x0006);          // bridge port0
  MmioOr16(APCIE_ECAM_BASE + (1ULL << 15) + 4, 0x0006);          // bridge port1 (FL1100 path)
  MmioOr16(APCIE_ECAM_BASE + (2ULL << 15) + 4, 0x0006);          // bridge port2
  MmioAndThenOr16(APCIE_ECAM_BASE + (2ULL << 20) + 4, (UINT16)~0x0400, 0x0006); // leaf: MEM|BM, INTx on

  DEBUG((DEBUG_ERROR, "HVLOG: NWOAS-EBS dart-window installed (low-RAM alias, IOVA base 0x%lx size 0x%lx), CMDs on\n",
         APCIE_WIN_IOVA_BASE, APCIE_WIN_SIZE));
}

EFI_STATUS EFIAPI
AppleDartIoMmuDxeInitialize(
  IN EFI_HANDLE        ImageHandle,
  IN EFI_SYSTEM_TABLE  *SystemTable
)
{
    UINT32 Midr;
    dt_node_t *DartNode[FixedPcdGet32(PcdAppleNumDwc3Controllers)];
    UINT64 DartReg[FixedPcdGet32(PcdAppleNumDwc3Controllers) * 2];
    UINT32 DartIndex = 0;
    UINT32 Params4; // U-Boot does this
    // PHYSICAL_ADDRESS Address;
    // PHYSICAL_ADDRESS L2;
    // INT32 Ntte;
    // INT32 NL1, NL2;
    INT32 sid, i;
    UINT32 Params2;
    CHAR8 DartNodeName[33];
    // BOOLEAN DartFound = TRUE; // assume the DART exists to start.
    //UINT32 Params4;


    //
    // set up the IOMMU. for now, we should only be really setting up the DARTs for the USB controllers,
    // but very likely that this will change in the future.
    
    //
    // Each DWC3 has two separate DARTs to manage requests but because the DWC3 DARTs are able to work in bypass mode, we can simply set bypass mode in this driver for each DART,
    // and then simply not register the protocol for any of them. (UEFI assumes direct DMA access is possible if no IOMMU protocol is present)
    // Note: this will NOT work for the USB-A controller, as that's on the PCIe bus (whose DARTs do NOT work in bypass mode), but other devices have a one device to one DART relation.
    // Also this driver is NOT a secure driver by virtue of setting up bypass mode.
    //


    //
    // Verify that we are on an Apple SoC by reading MIDR and checking the vendor ID bit,
    // bail out if not found.
    //
    Midr = ArmReadMidr();
    if(((Midr >> 24) & 0x61) == 0) {
      DEBUG((DEBUG_INFO, "MIDR: 0x%x\n", Midr));
      DEBUG((DEBUG_ERROR, "%a - not on an Apple SoC, DARTs not present, aborting\n", __FUNCTION__));
      ASSERT(FALSE);
      return EFI_NOT_FOUND;
    }

    //
    // NWOAS memory/DMA fix: compute the low DMA-window DART backing PA HERE (DXE init), from the
    // BootArgs struct that SEC copied to PcdBootArgsPointer (0x840000000) -- the same proven-safe
    // access SimpleFbDxe uses at line ~176. We must NOT use PcdSystemMemoryBase+PcdSystemMemorySize:
    // those are PcdsPatchableInModule and this module holds the UNPATCHED static defaults
    // (0x800000000 + 0x200000000 = 0xa00000000), a LIVE Windows RAM page rather than the carved
    // backing slice. phys_base+mem_size-APCIE_WIN_SIZE reproduces the m1n1 hv map_hw alias
    // (pcie_emul.py: phys_base+mem_size-0x20000000) and the AdtParser carve-out, so the DART's low
    // window and the hv's low IPA alias resolve to the SAME physical RAM. Cache it for the EBS
    // handler (which may run after 0x840000000 has been reclaimed).
    //
    {
      struct boot_args *NwoasBA = (struct boot_args *)FixedPcdGet64 (PcdBootArgsPointer);
      UINT64 PhysBase = NwoasBA->phys_base;
      UINT64 MemSize  = NwoasBA->mem_size;
      if ((PhysBase >= 0x800000000ULL) && (MemSize > APCIE_WIN_SIZE)) {
#if NWOAS_WINDOW_AFTER_RAM
        // S102: the hv now excludes the window backing from boot_args.mem_size, so the backing
        // starts exactly where guest RAM ends (m1n1 mem_top - win - skew == phys_base + mem_size).
        mApcieBackingPa = PhysBase + MemSize;
#else
        mApcieBackingPa = PhysBase + MemSize - APCIE_WIN_SIZE;
#endif
      } else {
        // BootArgs looked invalid (null-ish pointer / clobbered): fall back to the patchable PCDs and
        // shout, rather than program a wild DART PTE. This path is the OLD (buggy) behaviour, taken
        // only if boot_args is unreadable -- in which case the framebuffer/boot would already be dead.
        mApcieBackingPa = PcdGet64 (PcdSystemMemoryBase) + PcdGet64 (PcdSystemMemorySize);
        DEBUG ((DEBUG_ERROR,
                "HVLOG: NWOAS DART backing: BootArgs invalid (phys_base=0x%lx mem_size=0x%lx) -> fell back to PCD 0x%lx\n",
                PhysBase, MemSize, mApcieBackingPa));
      }
      DEBUG ((DEBUG_ERROR,
              "HVLOG: NWOAS DART backing computed 0x%lx (phys_base=0x%lx mem_size=0x%lx win=0x%lx)\n",
              mApcieBackingPa, PhysBase, MemSize, (UINT64)APCIE_WIN_SIZE));
    }

    //
    // Get the base addresses from the ADT. Right now there's no good way I know of to test for:
    //   a. the number of dies a multi-die capable SoC has.
    //   b. how many DARTs a given SoC die has.
    // Given that this driver is mainly meant to bring up USB controller DARTs and was mostly designed for that purpose, for now
    // only bring up the USB controller DARTs (which the following switch statement will assume hardcoded knowledge of for each SoC for now)
    // TODO: make this a dynamic lookup to keep the code SoC-agnostic.
    //

    //
    // USB-A DARTs used to be brought up in an earlier version of this driver, however due to issues with getting devices to enumerate
    // on the USB-A ports on supported devices, that code is disabled for the moment.
    //

    for(INT32 DartNodeIndex = 0; DartNodeIndex < FixedPcdGet32(PcdAppleNumDwc3Controllers); DartNodeIndex++) {
        AsciiSPrint(DartNodeName, ARRAY_SIZE(DartNodeName), "dart-usb%d", DartNodeIndex);
        DartNode[DartNodeIndex] = dt_get(DartNodeName);

        if(DartNode[DartNodeIndex] == NULL) {
            DEBUG((DEBUG_INFO, "Did not find node %a\n\n", DartNodeName));
            DartIndex += 2;
            continue;
        }

        dt_node_reg(DartNode[DartNodeIndex], 0, &DartReg[DartIndex++], NULL);
        DEBUG((DEBUG_INFO, "DART reg[0] for %a is 0x%llx \n", DartNodeName, DartReg[DartIndex - 1]));
        dt_node_reg(DartNode[DartNodeIndex], 1, &DartReg[DartIndex++], NULL);
        DEBUG((DEBUG_INFO, "DART reg[1] for %a is 0x%llx \n", DartNodeName, DartReg[DartIndex - 1]));
    }


    for(DartIndex = 0; DartIndex < FixedPcdGet32(PcdAppleNumDwc3Controllers) * 2; DartIndex++) {
        //
        // to avoid killing the serial console from UART proxy - leave darts for DFU ports alone.
        //
        if(DartIndex == 0 || DartIndex == 1 || DartIndex == 4 || DartIndex == 5) {
            DEBUG((DEBUG_INFO, "Skipping DFU port DART %d\n", DartIndex));
            continue;
        }
        //DEBUG((DEBUG_INFO, "Test0\n"));
        DartInfo[DartIndex].BaseAddress = DartReg[DartIndex];

        char *CompatibleStr;
        size_t CompatibleStrLength = 0;
        CompatibleStr = dt_node_prop(DartNode[DartIndex / 2], "compatible", &CompatibleStrLength);

        if( !AsciiStrCmp(CompatibleStr ,"dart,t8110")) {
            //
            // T8110 compatible DARTs have different setup.
            //
            DEBUG((DEBUG_INFO, "%a - Setting up T8110-compatible DART\n", __FUNCTION__));
            Params4 = MmioRead32(DartInfo[DartIndex].BaseAddress + DART_T8110_PARAMS4);
            DartInfo[DartIndex].Nsid = Params4 & DART_T8110_PARAMS4_NSID_MASK;
            DartInfo[DartIndex].Nttbr = 1;
            DartInfo[DartIndex].SidEnableBase = DART_T8110_SID_ENABLE_BASE;
            DartInfo[DartIndex].TcrBase = DART_T8110_TCR_BASE;
            DartInfo[DartIndex].TcrTranslateEnable = DART_T8110_TCR_TRANSLATE_ENABLE;
            DartInfo[DartIndex].TcrBypass = (DART_T8110_TCR_BYPASS_DAPF | DART_T8110_TCR_BYPASS_DART);
            DartInfo[DartIndex].TtbrBase = DART_T8110_TTBR_BASE;
            DartInfo[DartIndex].TtbrIsValid = DART_T8110_TTBR_VALID;
            DartInfo[DartIndex].BypassMode = FALSE; // Assume there's no bypass mode by default.
            DartInfo[DartIndex].TlbFlush = AppleDartT8110TlbFlush;

        }
        else {
            DEBUG((DEBUG_INFO, "%a - Setting up T8020-compatible DART\n", __FUNCTION__));
            DartInfo[DartIndex].Nsid = 16;
            DartInfo[DartIndex].Nttbr = 4;
            DartInfo[DartIndex].SidEnableBase = DART_T8020_SID_ENABLE;
            DartInfo[DartIndex].TcrBase = DART_T8020_TCR_BASE;
            DartInfo[DartIndex].TcrTranslateEnable = DART_T8020_TCR_TRANSLATE_ENABLE;
            DartInfo[DartIndex].TcrBypass = (DART_T8020_TCR_BYPASS_DAPF | DART_T8020_TCR_BYPASS_DART);
            DartInfo[DartIndex].TtbrBase = DART_T8020_TTBR_BASE;
            DartInfo[DartIndex].TtbrIsValid = DART_T8020_TTBR_VALID;
            DartInfo[DartIndex].BypassMode = FALSE; // Assume there's no bypass mode by default.
            DartInfo[DartIndex].TlbFlush = AppleDartT8020TlbFlush;
        }

        if((AsciiStrCmp(CompatibleStr ,"dart,t8110") == 0) || (AsciiStrCmp(CompatibleStr ,"dart,t6000") == 0)) {
            DartInfo[DartIndex].Shift = 4;
        }

        DartInfo[DartIndex].DmaVirtAddrBase = DART_PAGE_SIZE;
        DartInfo[DartIndex].DmaVirtAddrEnd = SIZE_4GB - DART_PAGE_SIZE;

        for(sid = 0; sid < DartInfo[DartIndex].Nsid; sid++) {
            MmioWrite32(DartInfo[DartIndex].BaseAddress + DART_TCR(DartInfo[DartIndex], sid), 0);
        }
        for(sid = 0; sid < DartInfo[DartIndex].Nsid; sid++) {
            for(i = 0; i < DartInfo[DartIndex].Nttbr; i++) {
                MmioWrite32(DartInfo[DartIndex].BaseAddress + DART_TTBR(DartInfo[DartIndex], sid, i), 0);
            }
        }

        DartInfo[DartIndex].TlbFlush((VOID *)&DartInfo[DartIndex]);

        Params2 = MmioRead32(DartInfo[DartIndex].BaseAddress + DART_PARAMS2);
        if((Params2 & DART_PARAMS2_BYPASS_SUPPORT) != 0) {
            DEBUG((DEBUG_INFO, "AppleDartIoMmuDxeInitialize: USB DART%d supports bypass mode\n", DartIndex));
            for(sid = 0; sid < DartInfo[DartIndex].Nsid; sid++) {
                MmioWrite32(DartInfo[DartIndex].BaseAddress + DART_TCR(DartInfo[DartIndex], sid), DartInfo[DartIndex].TcrBypass);
            }
            DartInfo[DartIndex].BypassMode = TRUE;
            //
            // Bypass mode means the controllers can just DMA right into physical memory so we skip installing the IOMMU protocol.
            //
        }

        //
        // if there's no bypass mode available for this DART, set up translation.
        // Warning: might not work for some devices given page size shenanigans
        // This code is disabled for now while I work out why USB-A DARTs aren't working.
        //
        // Ntte = DIV_ROUND_UP(DartInfo->DmaVirtAddrEnd, DART_PAGE_SIZE);
        // NL2 = DIV_ROUND_UP(Ntte, DART_PAGE_SIZE / sizeof(UINT64));
        // NL1 = DIV_ROUND_UP(NL2, DART_PAGE_SIZE / sizeof(UINT64));

        // DartInfo->L2 = AllocateAlignedPages(NL2 * DART_PAGE_SIZE, DART_PAGE_SIZE);
        // memset(DartInfo->L2, 0, NL2 * DART_PAGE_SIZE);
        // WriteBackInvalidateDataCacheRange((VOID *)DartInfo->L2, NL2 * DART_PAGE_SIZE);

        // DartInfo->L1 = AllocateAlignedPages(NL1 * DART_PAGE_SIZE, DART_PAGE_SIZE);
        // memset(DartInfo->L1, 0, NL1 * DART_PAGE_SIZE);
        // L2 = (PHYSICAL_ADDRESS)DartInfo->L2;
        // for(i = 0; i < NL2; i++) {
        //     DartInfo->L1[i] = (L2 >> DartInfo->Shift) | DART_L1_TABLE;
        //     L2 += DART_PAGE_SIZE;
        // }
        // WriteBackInvalidateDataCacheRange((VOID *)DartInfo->L1, NL1 * DART_PAGE_SIZE);

        // for(sid = 0; sid < DartInfo->Nsid; sid++) {
        //     Address = (PHYSICAL_ADDRESS)DartInfo->L1;
        //     for(i = 0; i < NL1; i++) {
        //         MmioWrite32(DartInfo->BaseAddress + DART_TTBR(DartInfo, sid, i), (Address >> DART_TTBR_SHIFT | DartInfo->TtbrIsValid));
        //         Address += DART_PAGE_SIZE;
        //     }
        // }
        // DartInfo->TlbFlush((VOID *)DartInfo);

        // for(i = 0; i < DartInfo->Nsid / 32; i++) {
        //     MmioWrite32(DartInfo->BaseAddress + DART_SID_ENABLE(DartInfo, i), ~0);
        // }

        // for(sid = 0; sid < DartInfo->Nsid; sid++) {
        //     MmioWrite32(DartInfo->BaseAddress + DART_TCR(DartInfo, sid), DartInfo->TcrTranslateEnable);
        // }

        // return gBS->InstallMultipleProtocolInterfaces (
        //                 &ImageHandle,
        //                 &gEdkiiIoMmuProtocolGuid,
        //                 &mAppleDartIoMmuProtocol,
        //                 NULL
        //                 );
    }
    //
    // NWOAS: set up real translation for the PCIe (apcie) DARTs and install the
    // IoMmu protocol so XhciDxe gets valid DMA (IOVA) addresses for the USB-A
    // FL1100 controller (which cannot use bypass mode).
    //
    DEBUG((DEBUG_ERROR, "HVLOG: AppleDartIoMmu init reached apcie setup\n"));
    SetupApcieDarts();
    if (mApcieDartReady) {
      EFI_STATUS ApcieStatus = gBS->InstallMultipleProtocolInterfaces(
                                     &ImageHandle,
                                     &gEdkiiIoMmuProtocolGuid,
                                     &mAppleDartIoMmuProtocol,
                                     NULL);
      DEBUG((DEBUG_ERROR, "HVLOG: AppleDartIoMmu IoMmu protocol install %r\n", ApcieStatus));
      ApcieStatus = gBS->CreateEvent(EVT_SIGNAL_EXIT_BOOT_SERVICES, TPL_NOTIFY,
                                     ApcieDartExitBootServicesHandler, NULL, &mApcieEbsEvent);
      DEBUG((DEBUG_ERROR, "HVLOG: NWOAS-EBS dart-window hook registered %r\n", ApcieStatus));
    } else {
      DEBUG((DEBUG_ERROR, "HVLOG: AppleDartIoMmu setup NOT ready, IoMmu NOT installed\n"));
    }

    DEBUG((DEBUG_INFO, "All done\n"));
    return EFI_SUCCESS;
}
