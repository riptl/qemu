/* Sparse physical tag storage. SPDX-License-Identifier: GPL-2.0-or-later */
#include "qemu/osdep.h"
#include "system/ram-quad-tags.h"

#define PAGE_SHIFT 12
#define QUAD_SHIFT 4
#define PAGE_MASK_LOW ((1u << PAGE_SHIFT) - 1)

typedef struct TagPage {
    uint64_t number;
    uint64_t bits[4];           /* 256 quadwords per 4 KiB */
} TagPage;

struct RamQuadTags {
    GMutex lock;
    GArray *pages;              /* sorted; independent of guest VA layout */
    uint64_t size;
    gint any;
};

static unsigned lower_bound(RamQuadTags *t, uint64_t number)
{
    unsigned lo = 0, hi = t->pages->len;
    while (lo < hi) {
        unsigned mid = lo + (hi - lo) / 2;
        if (g_array_index(t->pages, TagPage, mid).number < number) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static TagPage *find_page(RamQuadTags *t, uint64_t offset)
{
    uint64_t n = offset >> PAGE_SHIFT;
    unsigned i = lower_bound(t, n);
    if (i < t->pages->len && g_array_index(t->pages, TagPage, i).number == n) {
        return &g_array_index(t->pages, TagPage, i);
    }
    return NULL;
}

RamQuadTags *ram_quad_tags_new(uint64_t size)
{
    RamQuadTags *t = g_new0(RamQuadTags, 1);
    assert(size && !(size & 15));
    t->size = size;
    g_mutex_init(&t->lock);
    t->pages = g_array_new(false, false, sizeof(TagPage));
    return t;
}

void ram_quad_tags_free(RamQuadTags *t)
{
    if (t) {
        g_array_free(t->pages, true);
        g_mutex_clear(&t->lock);
        g_free(t);
    }
}

bool ram_quad_tags_track(RamQuadTags *t, uint64_t offset)
{
    TagPage page = { .number = offset >> PAGE_SHIFT };
    bool added;
    assert(offset < t->size);
    g_mutex_lock(&t->lock);
    unsigned i = lower_bound(t, page.number);
    added = i == t->pages->len || g_array_index(t->pages, TagPage, i).number != page.number;
    if (added) {
        g_array_insert_val(t->pages, i, page);
        g_atomic_int_set(&t->any, 1);
    }
    g_mutex_unlock(&t->lock);
    return added;
}

bool ram_quad_tags_any(RamQuadTags *t)
{
    return t && g_atomic_int_get(&t->any);
}

bool ram_quad_tags_tracked(RamQuadTags *t, uint64_t offset)
{
    bool found;
    if (!ram_quad_tags_any(t)) {
        return false;
    }
    assert(offset < t->size);
    g_mutex_lock(&t->lock);
    found = find_page(t, offset) != NULL;
    g_mutex_unlock(&t->lock);
    return found;
}

bool ram_quad_tags_get(RamQuadTags *t, uint64_t offset)
{
    unsigned q = (offset & PAGE_MASK_LOW) >> QUAD_SHIFT;
    bool value;
    assert(offset < t->size && !(offset & 15));
    g_mutex_lock(&t->lock);
    TagPage *p = find_page(t, offset);
    value = p && (p->bits[q / 64] & (UINT64_C(1) << (q % 64)));
    g_mutex_unlock(&t->lock);
    return value;
}

uint32_t ram_quad_tags_read32(RamQuadTags *t, uint64_t offset)
{
    uint32_t result = 0;
    assert(!(offset & 511) && offset < t->size && t->size - offset >= 512);
    g_mutex_lock(&t->lock);
    TagPage *p = find_page(t, offset);
    if (p) {
        unsigned q = (offset & PAGE_MASK_LOW) >> QUAD_SHIFT;
        for (unsigned i = 0; i < 32; ++i) {
            if (p->bits[(q + i) / 64] & (UINT64_C(1) << ((q + i) % 64))) {
                result |= UINT32_C(1) << (31 - i);
            }
        }
    }
    g_mutex_unlock(&t->lock);
    return result;
}

void ram_quad_tags_set(RamQuadTags *t, uint64_t offset)
{
    unsigned q = (offset & PAGE_MASK_LOW) >> QUAD_SHIFT;
    assert(offset < t->size && !(offset & 15));
    g_mutex_lock(&t->lock);
    TagPage *p = find_page(t, offset);
    assert(p);
    p->bits[q / 64] |= UINT64_C(1) << (q % 64);
    g_mutex_unlock(&t->lock);
}

void ram_quad_tags_copy(RamQuadTags *t, uint64_t dst, uint64_t src, uint64_t len)
{
    assert(!((dst | src | len) & 15));
    assert(dst <= t->size && len <= t->size - dst);
    assert(src <= t->size && len <= t->size - src);
    assert(dst + len <= src || src + len <= dst);
    ram_quad_tags_written(t, dst, len);
    for (uint64_t off = 0; off < len; off += 16) {
        if (ram_quad_tags_get(t, src + off)) {
            ram_quad_tags_set(t, dst + off);
        }
    }
}

void ram_quad_tags_written(RamQuadTags *t, uint64_t offset, uint64_t len)
{
    if (!len || !ram_quad_tags_any(t)) {
        return;
    }
    assert(offset < t->size && len <= t->size - offset);
    uint64_t last = offset + len - 1;
    g_mutex_lock(&t->lock);
    for (unsigned i = lower_bound(t, offset >> PAGE_SHIFT); i < t->pages->len; ++i) {
        TagPage *p = &g_array_index(t->pages, TagPage, i);
        if (p->number > (last >> PAGE_SHIFT)) {
            break;
        }
        uint64_t base = p->number << PAGE_SHIFT;
        unsigned q0 = (MAX(offset, base) - base) >> QUAD_SHIFT;
        unsigned q1 = (MIN(last, base | PAGE_MASK_LOW) - base) >> QUAD_SHIFT;
        for (unsigned q = q0; q <= q1; q++) {
            p->bits[q / 64] &= ~(UINT64_C(1) << (q % 64));
        }
    }
    g_mutex_unlock(&t->lock);
}
