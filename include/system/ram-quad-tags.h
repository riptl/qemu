/* Optional quadword metadata on fixed-size RAM. SPDX-License-Identifier: GPL-2.0-or-later */
#ifndef SYSTEM_RAM_QUAD_TAGS_H
#define SYSTEM_RAM_QUAD_TAGS_H

typedef struct RamQuadTags RamQuadTags;

/* All offsets are relative to the same RAMBlock, never a guest EA. */
RamQuadTags *ram_quad_tags_new(uint64_t size);
void ram_quad_tags_free(RamQuadTags *tags);
/* Registration is sticky. A new page must lose all cached fast writable
 * aliases before the caller may publish a tag. Registration sets no tags. */
bool ram_quad_tags_track(RamQuadTags *tags, uint64_t offset);
bool ram_quad_tags_any(RamQuadTags *tags);
bool ram_quad_tags_tracked(RamQuadTags *tags, uint64_t offset);
bool ram_quad_tags_get(RamQuadTags *tags, uint64_t offset);
/* MSB-first tag bitmap of 32 consecutive quads in a 512-byte block. */
uint32_t ram_quad_tags_read32(RamQuadTags *tags, uint64_t offset);
/* Call only after a successful, aligned, tagged STQ on tracked backing. */
void ram_quad_tags_set(RamQuadTags *tags, uint64_t offset);
/* Call only for bytes actually written; zero-length writes have no effect. */
void ram_quad_tags_written(RamQuadTags *tags, uint64_t offset, uint64_t len);
/* Copy tags for disjoint, quad-aligned ranges after the destination data write.
 * The caller must track destination pages and flush fast writable aliases first. */
void ram_quad_tags_copy(RamQuadTags *tags, uint64_t dst, uint64_t src, uint64_t len);
/* Four MSB-first 64-bit masks describe the 256 quads in one page. */
static inline bool ram_quad_tags_mask_selected(const uint64_t mask[4], unsigned q)
{
    return q < 256 && (mask[q / 64] & (UINT64_C(1) << (63 - q % 64)));
}
#endif
