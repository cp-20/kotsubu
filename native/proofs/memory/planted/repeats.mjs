// Which source row the filter can compare with the next group, even when it reuses a copy.
import { calls, gives, value, writes } from "./reasons.mjs";

const repeat = (what, name, from, to, why = gives) => [what, "repeats.h", name, from, to, why];
const area = (what, name, from, to, why = gives) => [what, "resize.c", name, from, to, why];

export default [
    ["the lower byte loses its sign before multiplication", "simd.h", "dot_pairs", "wasm_i16x8_shr(wasm_i16x8_shl(a, 8), 8)", "wasm_u16x8_shr(wasm_i16x8_shl(a, 8), 8)", gives],
    ["the upper byte uses bits of its neighbor", "simd.h", "dot_pairs", "wasm_i16x8_mul(wasm_i16x8_shr(a, 8), wasm_i16x8_shr(b, 8))", "wasm_i16x8_mul(wasm_i16x8_shr(a, 7), wasm_i16x8_shr(b, 8))", gives],
    ["the list of changes ends before the saved row number", "resize.h", "restart", "FIELDS((f)->repeats, used, held)", "FIELDS((f)->repeats, used, same)", writes],
    repeat("a new picture keeps the previous row number", "repeats_restart", "r->used = r->held = -1;", "r->used = -1;"),
    repeat("a new picture starts with a count of changed chunks", "repeats_restart", "r->used = r->held = -1;", "r->used = 0; r->held = -1;"),
    repeat("a new picture keeps the weight of an old row", "repeats_restart", "r->used = r->held = -1;", "r->used = r->held = -1; r->totals[1] = 1;"),
    repeat("a new filter has a copy before its first row", "repeats_new", "repeats_restart(r);", "repeats_restart(r); r->held = 1;"),
    repeat("a new filter skips the first comparisons", "repeats_new", "repeats_restart(r);", "repeats_restart(r); r->pause = 1;"),
    repeat("the comparison starts another row with an old count", "repeats_next", "r->used = -1;", "r->used = 0;"),
    repeat("the comparison forgets the weight of a usable row", "repeats_next", "r->totals[r->current] = r->pause ? 0 : total;", "r->totals[r->current] = 0;"),
    repeat("the last paused row has a usable weight", "repeats_next", "r->totals[r->current] = r->pause ? 0 : total;", "r->totals[r->current] = total;"),
    repeat("a pause after poor comparisons keeps a weight", "repeats_next", "r->totals[0] = r->totals[1] = 0;", "r->totals[0] = 0;"),
    repeat("the last four pixels of a chunk are never compared", "chunk_differs", "wasm_v128_load(rows + 16 * i)", "wasm_v128_load(rows + 16 * (i == 7 ? 0 : i))", value),
    repeat("any previous picture can supply the row above", "repeats_compare", "y > from || r->held == y", "y != 0", "only compare a copy with the group it precedes"),
    repeat("the rows within a group agree but the row above can differ", "repeats_compare", "same &= !differs;", "same &= !own[i];", value),
    repeat("a repeated row can skip the first copy", "repeats_keep", "same && r->held == from", "same"),
    repeat("the last byte of the row is missing", "repeats_keep", "memcpy(r->last, row, 4 * r->w);", "memcpy(r->last, row, 4 * r->w - 1);"),
    repeat("the copy has the number of the previous group", "repeats_keep", "r->held = next;", "r->held = from;"),
    area("finishing a row moves the saved row to the start of the block", "finish_row", "if (r)\n\t\trepeats_next(r, total);", "if (r) { repeats_next(r, total); r->last = r->copies; }", writes),
    area("finishing just the changed columns loses the offset", "add_different_columns", "if (opaque)\n\t\trepeats_next(r, total);", "if (opaque) { repeats_next(r, total); r->last = r->copies; }", writes),
    area("a group of equal rows can leave the old copy in place", "area_same_rows", "if (r)\n\t\trepeats_keep(r, row,", "if (r && !same)\n\t\trepeats_keep(r, row,"),
    area("a different row counts as equal", "area_same_rows", "same |= r->same;", "same = 1;", calls("repeats_keep")),
    area("the filter keeps the first of several rows", "area_rows", "repeats_keep(r, rows + row_offset(count - 1, count, stride)", "repeats_keep(r, rows + row_offset(0, count, stride)"),
    area("a group of source rows ends one row early", "resize_rows", "area_rows(f, rows, stride, n, out);", "area_rows(f, rows, stride, n > 1 ? n - 1 : n, out);"),
];
