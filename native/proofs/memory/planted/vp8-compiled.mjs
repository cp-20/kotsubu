// Mistakes in drawing and smoothing the macroblocks of lossy WebP files that only the proofs of the compiled code can see: see ../planted.mjs
import { silent, wrong } from "./reasons.mjs";

const draw = "vp8/draw.h", smooth = "vp8/smooth.h";
export default [
    ["an address can miss the fourth row above the luma plane", "proofs/memory/vp8-placement.h", "lossy_address", "const uint32_t start = above ? 4 * stride", "const uint32_t start = above ? 3 * stride", wrong, "lossy_address(0, 1)"],
    ["a left chroma neighbour aliases the end of the previous plane", "proofs/memory/vp8-placement.h", "lossy_address", "const uint32_t other = above ? 4 * half : left ? 4 : 0;", "const uint32_t other = above ? 4 * half : left ? 3 : 0;", wrong, "lossy_address(1, 0)"],
    ["a plane ends one byte past linear memory", "proofs/memory/vp8-placement.h", "lossy_address", "(1ull << 32);", "(1ull << 32) + 1;", wrong, "lossy_address(0, 0)"],
    ["the largest allowed VP8 row is excluded", "proofs/memory/vp8-placement.h", "lossy_address", "half <= 16384", "half < 16384", wrong, "lossy_address(1, 1)"],
    ["a macroblock starts a pixel too far left", "proofs/memory/vp8-placement.h", "lossy_offsets", "16 * (row_bytes) + 16 * (uint32_t) (x)", "16 * (row_bytes) + 15 * (uint32_t) (x)", wrong, "lossy_offsets"],
    ["the chroma row takes half the space it needs", "proofs/memory/vp8-placement.h", "lossy_offsets", "4 * (row_bytes) + 8 * (uint32_t) (x)", "2 * (row_bytes) + 8 * (uint32_t) (x)", wrong, "lossy_offsets"],
    ["the two chroma planes use the same starting address", "proofs/memory/vp8-placement.h", "lossy_offsets", "(apart) == VP8_PUT_APART(plane_bytes)", "(apart) == 0", wrong, "lossy_offsets"],
    ["the smoothing step doubles the stride", "proofs/memory/vp8-placement.h", "lossy_offsets", "(stride) == (step)", "(stride) == 2 * (step)", wrong, "lossy_offsets"],
    ["the last luma row shifts only at the largest distance", smooth, "lossy_placed", "wasm_v128_store(to + i * stride, rows[i]);", "wasm_v128_store(to + i * stride + ((i == 15) & (stride == 32768)), rows[i]);", wrong, "lossy_placed(4, 'all')"],
    ["a color row slips at a distance neither example has", smooth, "lossy_placed", "const int half = stride / 2;\n\tuint8_t *const to", "const int half = stride / 2 + (stride == 640);\n\tuint8_t *const to", wrong, "lossy_placed(1, 'all')"],
    ["the last plane starts one byte late at a particular separation", smooth, "lossy_placed", "*const v = u + apart;\n\tconst vec *const y", "*const v = u + apart + (apart == 4096);\n\tconst vec *const y", wrong, "lossy_placed(9, 'all')"],
    ["smoothing uses the next sample above at the minimum distance", smooth, "lossy_placed", "wasm_v128_load64_lane(v - (4 - i) * half, wasm_v128_load64_zero", "wasm_v128_load64_lane(v - (4 - i) * half + (stride == 32), wasm_v128_load64_zero", wrong, "lossy_placed(10, 'all')"],
    ["an outer edge changes the previous color row at distance 256", smooth, "lossy_placed", "wasm_v128_store64_lane(u - (4 - i) * half, lines.color[i], 0);", "wasm_v128_store64_lane(u - (4 - i) * half - (stride == 256), lines.color[i], 0);", wrong, "lossy_placed(15, 'all')"],
    ["the lower blocks on the right see their own row above", draw, "lossy_small", "EDGE_3(r[2], top, behind)", "EDGE_3(r[2], top, y ? top : behind)", wrong, "lossy_small"],
    ["all rows of small blocks see the row above the macroblock", draw, "lossy_small", "\t\ttop = bottom_row(r);\n", "", wrong, "lossy_small"],
    ["the left column of a small block is upside down", draw, "lossy_small", "const vec up = pick8(next, 4, 3, 2, 1, 0,", "const vec up = pick8(next, 1, 2, 3, 4, 0,", wrong, "lossy_small"],
    ["a small block has the mode of the next one", draw, "lossy_small", "m[1], c->y[4 * y + 1]", "m[2], c->y[4 * y + 1]", wrong, "lossy_small"],
    ["the same is added and taken away", draw, "lossy_changes", "narrow_i16x8(wasm_i16x8_sub(zero, low), wasm_i16x8_sub(zero, high))", "narrow_i16x8(low, high)", wrong, "lossy_changes(((0, 2)), 0)"],
    ["128 instead of the mean of one side", draw, "lossy_drawn", "return sides ? (sum", "return sides > 1 ? (sum", wrong, "lossy_drawn(0, 0, 0, 1, 0)"],
    ["changes are lost without a neighbour above", draw, "lossy_drawn", "to->y[i] = changed ? change_block", "to->y[i] = changed && has_above ? change_block", wrong, "lossy_drawn(0, 0, 0, 0, 1)"],
    ["the edge above comes before those in a macroblock", smooth, "lossy_placed", "\tsmooth_lines(&lines, at.left, at.inside, at.colors, s);\n\tif (at.left) {\n\t\tstore",
        "\tsmooth_lines(&lines, at.left, 0, at.colors, s);\n\tif (at.left) {\n\t\tstore", wrong, "lossy_placed(4, 40)"],
    ["rows of colors have the right distance only in small pictures", smooth, "lossy_placed", "\tconst int half = stride / 2;\n\tuint8_t *const to", "\tconst int half = stride > 1000 ? stride / 2 + 1 : stride / 2;\n\tuint8_t *const to", wrong, "lossy_placed(12, 1234)"],
    ["a plain block displaces chroma when its rows are 192 bytes apart", smooth, "lossy_placed", "const int half = stride / 2;\n\tvec rows[4];", "const int half = stride / 2 + (stride == 192);\n\tvec rows[4];", wrong, "lossy_placed(0, 'all')"],
    ["a sample of another macroblock in the same row changes", smooth, "lossy_placed", "\tfor (int i = 0; i < 16; i++)\n\t\twasm_v128_store(to + i * stride, rows[i]);\n",
        "\tfor (int i = 0; i < 16; i++)\n\t\twasm_v128_store(to + i * stride, rows[i]);\n\tto[3 * stride - 9] = 0;\n", silent, "lossy_placed(1, 40)"],
    ["edges in a macroblock have the limit of those between two", smooth, "lossy_seam", "look_at_seam(p, s, s->inner, 0)", "look_at_seam(p, s, s->outer, 0)", wrong, "lossy_seam(0)"],
    ["edges between macroblocks have the limit of those inside", smooth, "lossy_seam", "look_at_seam(p, s, s->outer, 1)", "look_at_seam(p, s, s->inner, 1)", wrong, "lossy_seam(1)"],
];
