// Mistakes that take one value for another, like the width for the height. In a proof of the compiled code, two such values
// may not be the same, or it would accept these: see ../planted.mjs
import { elsewhere, inexact, wrong } from "./reasons.mjs";

const planes = "gif-planes.c", png = "png-reader.c", deflate = "deflate.c";
export default [
    ["whole blocks are as far from each other as there are blocks", "jpeg-coefficients.h", "jpeg_slots", "read_slots(from, n, 3, out, step)", "read_slots(from, n, 3, out, n)", wrong],
    ["a rare change has the codes of the first component", "jpeg-lanes.h", "jpeg_changes", "long_dc(dc_of(lane_part[block_of(x)]), bits)", "long_dc(dc_of(lane_part[0]), bits)", elsewhere],
    ["a part of a frame has the pixels of its first rows", "webp.c", "webp_changed", "row = frame + line_start(r.y + y, h, w)", "row = frame + line_start(y, h, w)", wrong],
    ["the first row with marks counts from the start of the part", "webp.c", "webp_changed", "some = r.y + y < first", "some = y < first", wrong],
    ["both new rows are rounded like the first one", planes, "planes_rows", "round_up(16 * below.light[1] / 32", "round_up(16 * below.light[0] / 32", inexact],
    ["each line has the source rows of the first one", planes, "planes_rows", "pairs = p->rows + line_start(line, p->lines, p->row_pairs);\n\tfor", "pairs = p->rows + line_start(0, p->lines, p->row_pairs);\n\tfor", inexact],
    ["both new rows are divided by the weights of the first one", planes, "planes_columns", "(16 * p->across * below.light[1])", "(16 * p->across * below.light[0])", wrong],
    ["a reduced line is where the first one is", planes, "planes_columns", "all = product(units, terms), at = line_start(line, p->lines, p->stride / 2)", "all = product(units, terms), at = line_start(0, p->lines, p->stride / 2)", wrong],
    ["the last columns are those of the source", planes, "planes_spread", "columns = last_columns(p->out_w)", "columns = last_columns(p->w)", wrong],
    ["the second row is right behind the pixels of the first one", "resize.c", "resize_add", "*b = rows + at[n > 1 ? 1 : 0]", "*b = rows + (n > 1 ? 4 * w : 0)", elsewhere],
    ["the pixels that a part begins with are the first ones of the row", "resize.c", "resize_finish", "\tline += 4 * from;\n", "", wrong],
    ["pixels behind the part change, too", "shrink.c", "shrink_finish", "\tfor (; x + 4 <= end; x += 4)\n\tLOOP(\n\t\twrites(x, pair, whole(dst), whole(marks))\n\t\tkeeps(x >= entered(x) && x % 4 == 0 && x <= end && WALKED(pair, sizeof(Pair) * PRODUCT(x, pairs)))",
        "\tfor (; x + 4 <= s->out_w; x += 4)\n\tLOOP(\n\t\twrites(x, pair, whole(dst), whole(marks))\n\t\tkeeps(x >= entered(x) && x % 4 == 0 && x <= end && WALKED(pair, sizeof(Pair) * PRODUCT(x, pairs)))", elsewhere],
    ["a long match goes on at the start of the window", deflate, "deflate_same", "same_bytes(wasm_v128_load(p + n), p + n - distance)", "same_bytes(wasm_v128_load(p + n), window + n)", wrong],
    ["a match is compared with the start of the window", deflate, "deflate_better", "same_bytes(here, p - distance)", "same_bytes(here, window)", elsewhere],
    ["two rows of a pass are as far from each other as those of the picture", png, "png_rows", "\tconst uint8_t *in = row + step * (x / 4), *second = in + r->stride;", "\tconst uint8_t *in = row + step * (x / 4), *second = in + r->full_stride;", wrong],
    ["only the pixels of the last pass decide whether a picture is opaque", png, "png_alpha", "size = picture_size(r->full_w, r->full_h);\n\t/* Opaque", "size = picture_size(r->w, r->h);\n\t/* Opaque", wrong],
];
