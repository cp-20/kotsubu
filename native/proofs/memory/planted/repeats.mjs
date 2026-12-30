// Which source row the filter can compare with the next group, even when it reuses a copy.
import { calls, gives, value, writes } from "./reasons.mjs";

const repeat = (what, name, from, to, why = gives) => [what, "repeats.h", name, from, to, why];
const area = (what, name, from, to, why = gives) => [what, "resize.c", name, from, to, why];

export default [
    area("a turned strip uses its first pixel for every column", "strip_site", "+ STRIP_COLUMN(x, y, w, h, o);", "+ STRIP_COLUMN(0, y, w, h, o);", gives),
    area("being in the same row is enough to be at the same place", "strip_apart", "== (a == x && b == y))", "== (a == x || b == y))", gives),
    area("a quarter turn starts at the wrong edge", "place_row", "const int line = 0xd8 >> orientation", "const int line = 0x98 >> orientation", "the row is measured from the correct edge"),
    area("a forward copy leaves its final pixel where it was", "place_row", "from + first, 4 * (end - first));", "from + first, 4 * (end - first - 1));", "the forward copy has exactly the requested columns"),
    area("a forward copy starts every strip at column zero", "place_row", "from + first, 4 * (end - first));", "from, 4 * (end - first));", "the forward copy has exactly the requested columns"),
    area("turning a row repeats its first pixel", "place_row", "to[at] = from[x];", "to[at] = from[first];", value),
    area("turning a strip overwrites the first pixel of the output", "place_row", "to[at] = from[x];", "to[at] = from[x]; to[0] = from[x];", value),
    area("a mirrored strip stops a pixel early", "place_row", "x < end; x++, at += step)", "x + 1 < end; x++, at += step)", "the turned strip reaches its last column"),
    area("a forward row exits without doing the copy", "place_row", "memcpy(to + line_start(line, h, w) + first, from + first, 4 * (end - first));", "(void) line_start(line, h, w);", "a forward row includes a copy"),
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

export const programs = [
    ["the first coordinate ignores the mirror of orientation eight", "proofs/memory/strip-place.h", "Spec.Strip", "(o) == 7 || (o) == 8)", "(o) == 7 || (o) == 5)"],
    ["orientation four starts at the top", "proofs/memory/strip-place.h", "Spec.Strip", "(o) == 4 || (o) == 6", "(o) == 2 || (o) == 6"],
    ["the displayed width is unchanged on a quarter turn", "proofs/memory/strip-place.h", "Spec.Strip", "return STRIP_WIDTH(w, h, o);", "return w;"],
    ["a turned strip has the height of a source row", "proofs/memory/strip-place.h", "Spec.Strip", "return STRIP_HEIGHT(w, h, o);", "return h;"],
    ["a transposed pixel keeps its old horizontal coordinate", "proofs/memory/strip-place.h", "Spec.Strip", "return STRIP_COLUMN(x, y, w, h, o);", "return STRIP_ALONG(x, w, o);"],
    ["a transposed pixel keeps its old vertical coordinate", "proofs/memory/strip-place.h", "Spec.Strip", "return STRIP_ROW(x, y, w, h, o);", "return STRIP_LINE(y, h, o);"],
    ["a clockwise turn is its own inverse", "proofs/Spec/Strip.lean", "Spec.Strip", "if o = 6 then 8 else", "if o = 6 then 6 else"],
    ["every displayed row belongs to the first source row", "proofs/Spec/Strip.lean", "Spec.Strip", "toNat = g.at i j)", "toNat = g.at i 0)"],
    ["an unchanged orientation flips its vertical coordinate", "proofs/Spec/Light.lean", "Spec.Strip", "| _ => g\n", "| _ => .make g.w g.h fun x y => g.at x (bottom - y)\n"],
    ["a later strip may erase a pixel in an earlier one", "proofs/Spec/Strip.lean", "Spec.Strip", "→ out.at u v = old.at u v))", "→ out.at u v = old.at 0 v))"],
    ["seeing a strip in the right row is enough for every column", "proofs/Spec/Strip.lean", "Spec.Strip", "r ∈ rs, r.includes i j)\n    {u v", "r ∈ rs, j = r.y)\n    {u v"],
];
