/* POWER8 LP5 media profile. Geometry, not a list of LP5 slots or R/C bits. */
#ifndef SPAPR_POWERVM_VRMA_H
#define SPAPR_POWERVM_VRMA_H

#define POWERVM_VRMA_SHIFT 24
#define POWERVM_VRMA_PAGE (UINT64_C(1) << POWERVM_VRMA_SHIFT)

static inline uint64_t powervm_vrma_extent(SpaprMachineState *s)
{
    /* LP5's two full HPT sweeps bound the initial aperture at 256 MiB.
     * Neither all installed RAM nor the LID byte count defines this size. */
    return MIN(s->rma_size, UINT64_C(1) << 28);
}

static inline uint64_t powervm_vrma_slot(SpaprMachineState *s, uint64_t pa)
{
    /* Power ISA Book III VRMA; kvmppc_map_vrma: one primary entry per
     * group, last lane allocated before ordinary mappings. */
    uint64_t vsid = (SLB_VSID_VRMA & SLB_VSID_VSID) >> SLB_VSID_SHIFT_1T;
    uint64_t groups = (UINT64_C(1) << s->htab_shift) / HASH_PTEG_SIZE_64;
    uint64_t hash = vsid ^ (vsid << 25) ^ (pa >> POWERVM_VRMA_SHIFT);
    return (hash & (groups - 1)) * HPTES_PER_GROUP + HPTES_PER_GROUP - 1;
}

static inline uint64_t powervm_vrma_v(uint64_t pa)
{
    return SLB_VSID_VRMA | ((pa >> 16) & HPTE64_V_AVPN) |
           HPTE64_V_LARGE | HPTE64_V_VALID;
}

/* The normal table is the authority. Don't reinterpret arbitrary large
 * entries or expose a host frame as a partition-real address. */
static inline bool powervm_vrma_live(SpaprMachineState *s, uint64_t slot,
                                  uint64_t v, uint64_t r)
{
    uint64_t pa = r & HPTE64_R_RPN;
    return !(pa & (POWERVM_VRMA_PAGE - 1)) && pa < powervm_vrma_extent(s) &&
           slot == powervm_vrma_slot(s, pa) &&
           (v & ~(UINT64_C(0x18) | HPTE64_V_HPTE_DIRTY)) == powervm_vrma_v(pa) &&
           (r & ~(HPTE64_R_R | HPTE64_R_C | HPTE64_R_TS)) == (pa | HPTE64_R_M | 2);
}
#endif
