/* Fixed partition, supervisor AS, 4K pages. The index supplies provenance,
 * not translation: the CPU must still perform the full hash/permission walk. */
#ifndef PPC_POWERVM_MEDIA_HPT_H
#define PPC_POWERVM_MEDIA_HPT_H
#include "cpu.h"

typedef struct PowerVMMediaPage {
    uint64_t vpn, real, slot, asr, pid, lpid;
    bool dynamic;
    uint8_t data_pp; /* checked supervisor data-only Insert PP; zero if absent */
} PowerVMMediaPage;

static inline void powervm_media_bind_vpn(PowerPCCPU *cpu, uint64_t vpn, uint64_t real,
                                       uint64_t slot, bool dynamic, uint8_t data_pp)
{
    PowerVMMediaPage *p = g_new(PowerVMMediaPage, 1);
    *p = (PowerVMMediaPage){.vpn = vpn, .real = real, .slot = slot,
        .dynamic = dynamic, .data_pp = data_pp, .asr = cpu->env.spr[SPR_ASR],
        .pid = cpu->env.spr[SPR_BOOKS_PID], .lpid = cpu->env.spr[SPR_LPIDR]};
    g_hash_table_insert(cpu->powervm_media_pages, &p->vpn, p);
}

static inline void powervm_media_bind(PowerPCCPU *cpu, uint64_t ea, uint64_t real,
                                   uint64_t slot, bool dynamic, uint8_t data_pp)
{
    powervm_media_bind_vpn(cpu, ea >> 12, real, slot, dynamic, data_pp);
}

static inline PowerVMMediaPage *powervm_media_page_vpn(PowerPCCPU *cpu, uint64_t vpn)
{
    return cpu->powervm_media_pages ? g_hash_table_lookup(cpu->powervm_media_pages, &vpn) : NULL;
}

static inline PowerVMMediaPage *powervm_media_page(PowerPCCPU *cpu, uint64_t ea)
{
    return powervm_media_page_vpn(cpu, ea >> 12);
}

static inline bool powervm_media_page_domain(PowerPCCPU *cpu, const PowerVMMediaPage *p)
{
    return p && (!p->dynamic || (p->asr == cpu->env.spr[SPR_ASR] &&
        p->pid == cpu->env.spr[SPR_BOOKS_PID] && p->lpid == cpu->env.spr[SPR_LPIDR]));
}
#endif
