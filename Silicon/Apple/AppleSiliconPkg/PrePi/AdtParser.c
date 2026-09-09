/*
 * Copyright (c) 2015, Linaro Ltd. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause-Patent
 */

#include <Uefi.h>
#include <Library/BaseMemoryLib.h>
#include <Library/DebugAgentLib.h>
#include <Library/DebugLib.h>
#include <Library/AppleDTLib.h>

#define ALIGN_UP(x, a)   (((x) + ((a) - 1)) & ~((a) - 1))

BOOLEAN
EarlySetup (
  IN VOID     *BootArgsAddr,
  OUT UINT64  *SystemMemoryBase,
  OUT UINT64  *SystemMemorySize,
  IN    VOID  *PcdBootArgsDest,
  IN    VOID  *PcdAdtDest
  )
{

  struct boot_args *BootArgs = (struct boot_args *)BootArgsAddr;

  CopyMem(PcdBootArgsDest, BootArgsAddr, sizeof(struct boot_args));
  CopyMem(PcdAdtDest, (VOID*)BootArgs->devtree - BootArgs->virt_base + BootArgs->phys_base, BootArgs->devtree_size);

  if(dt_check(PcdAdtDest, BootArgs->devtree_size, NULL) != 0) {
    DEBUG((EFI_D_INFO | EFI_D_LOAD | EFI_D_ERROR, "no ADT supplied, exiting\n"));
    return FALSE;
  }

  *SystemMemoryBase = BootArgs->phys_base;
  //
  // NWOAS EXP-5 5c (low-RAM DMA alias for the platform xHCI): carve the TOP 0xE0000000 (3.5GB) of
  // guest RAM out of the UEFI/Windows system-memory map. That top slice is the "backing" that the
  // m1n1 hv aliases to the low IPA window (base 0x20000000, size 0xE0000000) so the FL1100 xHCI --
  // behind a 32-bit-IOVA Apple PCIe DART -- has device-reachable RAM below 4GB. Excluding it here
  // means neither UEFI nor Windows ever allocates it directly, while it stays real RAM reachable
  // through the alias. Keep in sync with (carve size == window size == 0xE0000000):
  //   - AppleDartIoMmuDxe backing = phys_base + mem_size - APCIE_WIN_SIZE (this reduced top)
  //   - hv map_hw alias backing    = phys_base + mem_size - win_size  (pcie_emul; same address)
  //   - MemoryInitPeiLib window    = [0x20000000, 0x100000000) as the sole Conventional pool
  //   - DSDT _DMA _TRA = 0 (device == the low IPA window; no >4GB translation needed)
  //
  *SystemMemorySize = BootArgs->mem_size - 0x100000000;   // EXP-5 5c-v7: carve top 4GB (window base 0, size 4GB)

  //
  // NWOAS EXP-5 5c (coherence, EARLY backing signal): emit the low-window backing PA HERE, in
  // EarlySetup (PrePi/SEC), which runs BEFORE DxeMain's CoreInitializeMemoryServices seeds the DXE
  // pool from the window. Under Method A the window is the ONLY Conventional pool, so DXE writes to
  // it from pool-init onward; the hv alias must therefore carry the CORRECT backing BEFORE that. The
  // hv breaker (pcie_emul-exp5.py) parses "backing PA 0x..." from the serial and re-maps its alias
  // to match -- previously it only saw the DART's per-Map log (during BDS, AFTER the pool is in use),
  // so the deferred re-map would shift already-written DXE data by the ~208KB inner-m1n1 skew and
  // corrupt the boot. Logging the SAME value (SystemMemoryBase+SystemMemorySize == mApcieBackingPa ==
  // phys_base+mem_size-WIN_SIZE) here lets the breaker correct the alias while the window is still
  // untouched. DEBUG_ERROR level so it reaches the m1n1 serial in real time (same path as the DART's
  // HVLOG lines, AppleDartIoMmuDxe.c:543).
  //
  DEBUG((DEBUG_ERROR, "HVLOG: NWOAS EARLY DART IOVA 0x0..0x100000000 -> backing PA 0x%llx (EarlySetup, pre-DXE)\n",
         (UINT64)(*SystemMemoryBase + *SystemMemorySize)));

  PatchPcdSet64(PcdFrameBufferAddress, BootArgs->video.base);
  PatchPcdSet64(PcdFrameBufferSize, ALIGN_UP(BootArgs->video.stride * BootArgs->video.height, 0x4000)); // for notched/internal displays, the FB size has to be aligned up!

  DEBUG((EFI_D_INFO | EFI_D_LOAD | EFI_D_ERROR, "Framebuffer address loaded to PCDs: 0x%llx (size 0x%llx)\n", PcdGet64(PcdFrameBufferAddress), PcdGet64(PcdFrameBufferSize)));

  return TRUE;
}
