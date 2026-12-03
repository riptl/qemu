/* Unit tests for the backing-relative store, not a CPU/translation test. */
#include "qemu/osdep.h"
#include "system/ram-quad-tags.h"

static void test_granules(void)
{
    RamQuadTags *a = ram_quad_tags_new(8192), *b = ram_quad_tags_new(8192);
    const uint64_t x = 0xff0;
    g_assert_true(ram_quad_tags_track(a, x));
    g_assert_false(ram_quad_tags_track(a, x + 8));
    g_assert_false(ram_quad_tags_get(a, x));
    g_assert_true(ram_quad_tags_track(a, x + 16));
    ram_quad_tags_set(a, x - 16);
    ram_quad_tags_set(a, x);
    ram_quad_tags_set(a, x + 16);
    ram_quad_tags_set(a, x + 32);
    g_assert_false(ram_quad_tags_get(b, x)); /* different backing */
    ram_quad_tags_written(a, x + 16, 0);
    g_assert_true(ram_quad_tags_get(a, x + 16));
    ram_quad_tags_written(a, x + 15, 2); /* cross quad + page */
    g_assert_true(ram_quad_tags_get(a, x - 16));
    g_assert_false(ram_quad_tags_get(a, x));
    g_assert_false(ram_quad_tags_get(a, x + 16));
    g_assert_true(ram_quad_tags_get(a, x + 32));
    for (unsigned i = 0; i != 16; i++) {
        ram_quad_tags_set(a, x);
        ram_quad_tags_written(a, x + i, 1);
        g_assert_false(ram_quad_tags_get(a, x));
        g_assert_true(ram_quad_tags_tracked(a, x));
    }
    ram_quad_tags_free(a);
    ram_quad_tags_free(b);
}

static void test_oracle(void)
{
    enum { SIZE = 5 * 4096, QUADS = SIZE / 16 };
    RamQuadTags *map = ram_quad_tags_new(SIZE);
    bool ref[QUADS] = { false };
    GRand *rng = g_rand_new_with_seed(0x260);
    for (unsigned i = 0; i < 1000; i++) {
        unsigned q = g_rand_int_range(rng, 0, QUADS);
        ram_quad_tags_track(map, q * 16);
        ram_quad_tags_set(map, q * 16);
        ref[q] = true;
        if (i % 3 == 0) {
            unsigned off = g_rand_int_range(rng, 0, SIZE);
            unsigned len = g_rand_int_range(rng, 0, MIN(SIZE - off, 400) + 1);
            ram_quad_tags_written(map, off, len);
            for (unsigned j = off; j < off + len; j++) {
                ref[j / 16] = false;
            }
        }
        for (unsigned j = 0; j < QUADS; j++) {
            g_assert_cmpint(ram_quad_tags_get(map, j * 16), ==, ref[j]);
        }
    }
    ram_quad_tags_free(map);
    g_rand_free(rng);
}

static void test_sparse(void)
{
    uint64_t size = UINT64_C(1) << 49;
    RamQuadTags *t = ram_quad_tags_new(size);
    g_assert_true(ram_quad_tags_track(t, size - 16));
    ram_quad_tags_set(t, size - 16);
    g_assert_true(ram_quad_tags_track(t, 0));
    ram_quad_tags_set(t, 0);
    ram_quad_tags_written(t, 16, size - 17);
    g_assert_true(ram_quad_tags_get(t, 0));
    g_assert_false(ram_quad_tags_get(t, size - 16));
    g_assert_false(ram_quad_tags_tracked(t, size / 2));
    ram_quad_tags_free(t);
}

static void test_copy(void)
{
    RamQuadTags *t = ram_quad_tags_new(3 * 4096);
    ram_quad_tags_track(t, 0);
    ram_quad_tags_track(t, 4096);
    ram_quad_tags_track(t, 8192);
    ram_quad_tags_set(t, 16);
    ram_quad_tags_set(t, 4096 - 16);
    ram_quad_tags_set(t, 4096);       /* overwritten by a clear source */
    ram_quad_tags_set(t, 8192);       /* guard beyond destination */
    ram_quad_tags_copy(t, 4096, 0, 4096);
    for (unsigned off = 0; off < 4096; off += 16) {
        g_assert_cmpint(ram_quad_tags_get(t, 4096 + off), ==,
                        ram_quad_tags_get(t, off));
    }
    g_assert_true(ram_quad_tags_get(t, 8192));
    g_assert_true(ram_quad_tags_get(t, 16));
    /* Partial aligned copies change only the requested destination quads. */
    ram_quad_tags_set(t, 4096 + 16);
    ram_quad_tags_set(t, 4096 + 32);
    ram_quad_tags_set(t, 4096 + 80);
    ram_quad_tags_set(t, 48);
    ram_quad_tags_copy(t, 4096 + 32, 32, 48);
    g_assert_true(ram_quad_tags_get(t, 4096 + 16));
    g_assert_false(ram_quad_tags_get(t, 4096 + 32));
    g_assert_true(ram_quad_tags_get(t, 4096 + 48));
    g_assert_false(ram_quad_tags_get(t, 4096 + 64));
    g_assert_true(ram_quad_tags_get(t, 4096 + 80));
    ram_quad_tags_free(t);
}

static void test_page_mask(void)
{
    RamQuadTags *t = ram_quad_tags_new(8192);
    uint64_t masks[4] = { UINT64_C(0x8000000000000001),
                          UINT64_C(0x4000000000000000),
                          UINT64_C(0x0000000078000000), 1 };
    ram_quad_tags_track(t, 0);
    ram_quad_tags_track(t, 4096);
    ram_quad_tags_set(t, 2 * 16); /* unselected tag survives */
    ram_quad_tags_set(t, 4096);   /* neighbouring page survives */
    for (unsigned q = 0; q < 256; ++q) {
        if (ram_quad_tags_mask_selected(masks, q)) {
            ram_quad_tags_set(t, 16 * q);
        }
    }
    for (unsigned q = 0; q < 256; ++q) {
        bool selected = q == 0 || q == 63 || q == 65 ||
                        (q >= 161 && q <= 164) || q == 255;
        g_assert_cmpint(ram_quad_tags_get(t, 16 * q), ==, selected || q == 2);
    }
    g_assert_false(ram_quad_tags_mask_selected(masks, 256));
    g_assert_true(ram_quad_tags_get(t, 4096));
    ram_quad_tags_free(t);
}

static void test_read32(void)
{
    RamQuadTags *t = ram_quad_tags_new(8192);
    g_assert_cmphex(ram_quad_tags_read32(t, 4096), ==, 0);
    ram_quad_tags_track(t, 0);
    ram_quad_tags_set(t, 0);
    ram_quad_tags_set(t, 31 * 16);
    ram_quad_tags_set(t, 32 * 16);
    ram_quad_tags_set(t, 65 * 16);
    ram_quad_tags_set(t, 255 * 16);
    const uint32_t expected[8] = { 0x80000001, 0x80000000, 0x40000000,
                                   0, 0, 0, 0, 1 };
    for (unsigned i = 0; i < 8; ++i) {
        g_assert_cmphex(ram_quad_tags_read32(t, i * 512), ==, expected[i]);
    }
    const uint64_t masks[4] = { UINT64_C(0x0140507080900102),
                                UINT64_C(0xf00000000000000f),
                                UINT64_C(0x8000000000000001),
                                UINT64_C(0x01550000ff000002) };
    ram_quad_tags_written(t, 0, 4096);
    for (unsigned q = 0; q < 256; ++q) {
        if (ram_quad_tags_mask_selected(masks, q)) {
            ram_quad_tags_set(t, q * 16);
        }
    }
    for (unsigned i = 0; i < 8; ++i) {
        uint32_t part = i % 2 ? masks[i / 2] : masks[i / 2] >> 32;
        g_assert_cmphex(ram_quad_tags_read32(t, i * 512), ==, part);
    }
    ram_quad_tags_free(t);
}

int main(int argc, char **argv)
{
    g_test_init(&argc, &argv, NULL);
    g_test_add_func("/quad-tags/granules", test_granules);
    g_test_add_func("/quad-tags/oracle", test_oracle);
    g_test_add_func("/quad-tags/sparse", test_sparse);
    g_test_add_func("/quad-tags/copy", test_copy);
    g_test_add_func("/quad-tags/page-mask", test_page_mask);
    g_test_add_func("/quad-tags/read32", test_read32);
    return g_test_run();
}
