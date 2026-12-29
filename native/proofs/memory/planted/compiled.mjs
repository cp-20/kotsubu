// Mistakes that take one value for another, like the width for the height. In a proof of the compiled code, two such values
// may not be the same, or it would accept these: see ../planted.mjs
import { elsewhere, inexact, wrong } from "./reasons.mjs";

const planes = "gif-planes.c", png = "png-reader.c", deflate = "deflate.c";
export default [
    ["a short row of one color forgets what was covered before a change", "svg/paint.c", "svg_row", "\t\t\tsum += cell;\n", "\t\t\tsum = cell;\n", wrong, "svg_row(2, 1, 0, (0, 1))"],
    ["a short row of one color rounds what is covered down", "svg/paint.c", "svg_row", "const uint32_t steps = (covered + (1 << 13)) >> 14;", "const uint32_t steps = covered >> 14;", wrong, "svg_row(2, 0, 0, (0))"],
    ["whole blocks are as far from each other as there are blocks", "jpeg-coefficients.h", "jpeg_slots", "read_slots(from, n, 3, out, step)", "read_slots(from, n, 3, out, n)", wrong, "jpeg_slots(3, 4, 6, 5, 2)"],
    ["wave 6 folds into the ends with too much of the others", "jpeg-pixels.h", "jpeg_six", "SIX_0 = -17344,", "SIX_0 = -19344,", inexact, "jpeg_six(1, 1.916)"],
    ["six samples are half a level too dark", "jpeg-pixels.h", "jpeg_six", "v[0] = wasm_i16x8_add(v[0], SPLAT16(6));", "v[0] = wasm_i16x8_add(v[0], SPLAT16(0));", inexact, "jpeg_six(0, 1.666)"],
    ["six samples of a block can have steps below zero", "jpeg-reader.c", "jpeg_six_row", "c->sample_stride, c->folds) | (negative < 0);", "c->sample_stride, c->folds);", wrong, "jpeg_six_row(1, 0)"],
    ["a rare change has the codes of the first component", "jpeg-lanes.h", "jpeg_changes", "long_dc(dc_of(lane_part[block_of(x)]), bits)", "long_dc(dc_of(lane_part[0]), bits)", elsewhere, "jpeg_changes(3, (1, 5))"],
    ["a part of a frame has the pixels of its first rows", "webp.c", "webp_changed", "row = frame + line_start(r.y + y, h, w)", "row = frame + line_start(y, h, w)", wrong, "webp_changed(19, 1, 0, 2, 0, 0, 1)"],
    ["the first row with marks counts from the start of the part", "webp.c", "webp_changed", "some = r.y + y < first", "some = y < first", wrong, "webp_changed(19, 2, 0, 2, 3, 1, 2)"],
    ["both new rows are rounded like the first one", planes, "planes_rows", "round_up(16 * below.light[1] / 32", "round_up(16 * below.light[0] / 32", inexact, "planes_rows((7), ((3, 3)), 0)"],
    ["each line has the source rows of the first one", planes, "planes_rows", "pairs = p->rows + line_start(line, p->lines, p->row_pairs);\n\tfor", "pairs = p->rows + line_start(0, p->lines, p->row_pairs);\n\tfor", inexact, "planes_rows((3, 4, 5), ((3, 0), (0, 3)), 0)"],
    ["both new rows are divided by the weights of the first one", planes, "planes_columns", "(16 * p->across * below.light[1])", "(16 * p->across * below.light[0])", wrong, "planes_columns(0, 1, 1, 16384, (254, 190), 64000, 2, 1)"],
    ["a reduced line is where the first one is", planes, "planes_columns", "all = product(units, terms), at = line_start(line, p->lines, p->stride / 2)", "all = product(units, terms), at = line_start(0, p->lines, p->stride / 2)", wrong, "planes_columns(0, 1, 1, 16384, (254, 190), 64000, 2, 1)"],
    ["the last columns are those of the source", planes, "planes_spread", "columns = last_columns(p->out_w)", "columns = last_columns(p->w)", wrong, "planes_spread(16, 2, 0, 2)"],
    ["the second row is right behind the pixels of the first one", "resize.c", "resize_add", "*b = rows + at[n > 1 ? 1 : 0], *c = rows + at[n > 2 ? 2 : 0], *d = rows + at[n > 2 ? 3 : 0];\n\tconst vec wa", "*b = rows + (n > 1 ? 4 * w : 0), *c = rows + at[n > 2 ? 2 : 0], *d = rows + at[n > 2 ? 3 : 0];\n\tconst vec wa", elsewhere, "resize_add(2, 0)"],
    ["the pixels that a part begins with are the first ones of the row", "resize.c", "resize_finish", "\tline += 4 * from;\n", "", wrong, "resize_finish(0, 2, 0)"],
    ["pixels behind the part change, too", "shrink.c", "shrink_finish", "\tfor (; x + 4 <= end; x += 4)\n\tLOOP(\n\t\twrites(x, pair, whole(dst), whole(marks))", "\tfor (; x + 4 <= s->out_w; x += 4)\n\tLOOP(\n\t\twrites(x, pair, whole(dst), whole(marks))", elsewhere, "shrink_finish(1, 0, 1)"],
    ["with effort \"small\", waves of small pictures need as much as in large ones and more", "vp8/encoder.c", "lossy_steps", "LARGE_PICTURE ? 0.05f : 0.015f", "LARGE_PICTURE ? 0.05f : 0.06f", wrong, "lossy_steps(16)"],
    ["with effort \"small\", half of the waves need as much as usual if the means are elsewhere", "vp8/encoder.c", "lossy_steps", "\tto->large.least[1] = to->small.least[1];\n", "", wrong, "lossy_steps(16)"],
    ["an area of one color has the brightness of another one", "jpeg-writer.c", "jpeg_halves", "known_bright = wasm_v128_load(y + i);", "", inexact, "jpeg_halves(2, 'opaque')"],
    ["both rows of indices are the first one", "shrink.c", "shrink_half_indices", "*const b = rows + (indexed ? 1 : 4) * w;", "*const b = rows + (indexed ? 0 : 4 * w);", wrong, "shrink_half_indices(0, 1)"],
    ["new blocks have what was in their place", "strips.c", "resize_blocks", "old = wasm_i16x8_splat(new ? 0 : -1)", "old = wasm_i16x8_splat(-1)", wrong, "resize_blocks(2, 2, 0, 1, 1, 1)"],
    ["a long match goes on at the start of the window", deflate, "deflate_same", "same_bytes(wasm_v128_load(p + n), p + n - distance)", "same_bytes(wasm_v128_load(p + n), window + n)", wrong, "deflate_same(7, 16, 17)"],
    ["a match is compared with the start of the window", deflate, "deflate_better", "same_bytes(here, window + at - distance)", "same_bytes(here, window)", elsewhere, "deflate_better(9, 20)"],
    ["two rows of a pass are as far from each other as those of the picture", png, "png_rows", "\tconst uint8_t *in = row + step * (x / 4), *second = in + r->stride;", "\tconst uint8_t *in = row + step * (x / 4), *second = in + r->full_stride;", wrong, "png_rows(2, 8, 1, (3, 3), '')"],
    ["only the pixels of the last pass decide whether a picture is opaque", png, "png_alpha", "size = picture_size(r->full_w, r->full_h);\n\t/* Opaque", "size = picture_size(r->w, r->h);\n\t/* Opaque", wrong, "png_alpha(6)"],
    ["four rows are copied although a pixel has another corner", "vp8l-predict.c", "lossless_predicted", "if (!wasm_i32x4_all_true(others))", "if (!wasm_v128_any_true(others))", wrong, "lossless_predicted(6, 8, 8, 3, (11)) part 1 of 4"],
    ["the last row has a difference, but nobody looks at it", "vp8l-predict.c", "lossless_predicted", "wasm_v128_or(v[2], v[3]))) && copy_steps", "v[2])) && copy_steps", wrong, "lossless_predicted(6, 8, 8, 3, (11)) part 1 of 4"],
];
