// Mistakes in reading the coefficients of a JPEG block, see ../planted.mjs
export default [
    ["a segment begins with eight zero bits", "jpeg-bits.h", "bits_start", "\tb->bits = b->count = b->over = 0;\n", "\tb->bits = b->over = 0;\n\tb->count = 8;\n"],
    ["a segment begins with a bit of the one before", "jpeg-bits.h", "bits_start", "\tb->bits = b->count = b->over = 0;\n", "\tb->count = b->over = 0;\n"],
    ["a segment begins with a byte of the one before", "jpeg-bits.h", "bits_start", "\tb->at = b->end - 8;\n", "\tb->at = b->end - 7;\n"],
    ["the first coefficient forgets the one before", "jpeg-reader.c", "first_coefficient", "\trefill_next(input, in);\n\tSAYS_DC(input, b->dc, c, sums[b->component]);\n", "\tsums[b->component] = 0;\n\trefill_next(input, in);\n\tSAYS_DC(input, b->dc, c, sums[b->component]);\n"],
    ["a first coefficient changes the sum of another component", "jpeg-reader.c", "first_coefficient", "\tsums[b->component] += change + difference(e, in->bits);\n", "\tsums[b->component] += change + difference(e, in->bits);\n\tsums[(b->component + 1) & 3] = 0;\n"],
    ["a block loses the sum of its component", "jpeg-reader.c", "sequential_block", "\tblock[0] = sums[b->component];\n", "\tblock[0] = sums[b->component];\n\tsums[b->component] = 0;\n"],
    ["a block changes the sum of another component", "jpeg-reader.c", "sequential_block", "\tblock[0] = sums[b->component];\n", "\tblock[0] = sums[b->component];\n\tsums[(b->component + 1) & 3] = 0;\n"],
    ["two waves change places", "jpeg-coefficients.h", "says_place", "{ [BEYOND] = 126, 110, 124,", "{ [BEYOND] = 110, 126, 124,"],
    ["a wave is missing in a half of the size", "jpeg-coefficients.h", "says_place", "{ [BEYOND + 39] = 30, 0, 0,", "{ [BEYOND + 39] = 0, 0, 0,"],
    ["a wave is missing in a quarter of the size", "jpeg-coefficients.h", "says_place", "{ [BEYOND + 59] = 6, 0, 2, 4 }", "{ [BEYOND + 59] = 0, 0, 2, 4 }"],
    ["the steps of two waves change places", "jpeg-reader.c", "jpeg_order", "\t0, 1, 8, 16, 9,", "\t0, 8, 1, 16, 9,"],
];
