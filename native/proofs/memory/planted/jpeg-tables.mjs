// Mistakes in the steps of a JPEG file, and in the program which says what they are, see ../planted.mjs
import { calls, gives, keeps, value, writes } from "./reasons.mjs";

export default [
    // The search inside a scan
    ["the marker load repeats its first byte", "jpeg-reader.c", "jpeg_marker_load", "remember(p, data);\n\treturn wasm_v128_load(p);", "remember(p, data);\n\treturn wasm_i8x16_splat((int8_t) *p);", gives],
    ["a marker in the second group of sixteen bytes is skipped", "jpeg-reader.c", "skip_scan", "b = MARKS_AT(data + pos + 16)", "b = MARKS_AT(data + pos + 32)", value],
    ["a quantization marker is taken for scan data", "jpeg-reader.c", "skip_scan", "(data[pos + 1] & 0xf8) != 0xd0 && data[pos + 1] != 0xff", "(data[pos + 1] & 0xf8) != 0xd0 && data[pos + 1] != 0xff && data[pos + 1] != 0xdb", value],
    ["a restart marker ends the search for a table", "jpeg-reader.c", "skip_scan", "(data[pos + 1] & 0xf8) != 0xd0 && data[pos + 1] != 0xff", "data[pos + 1] != 0xff", gives],

    ["a single table of eight-bit steps is ignored", "jpeg-reader.c", "read_contents", "case 0xdb:\n\t\treturn read_quantization(r, data, n);", "case 0xdb:\n\t\treturn n == 65 ? 0 : read_quantization(r, data, n);", gives],

    // The table and the scan header
    ["a frame refuses an allowed fourth table", "jpeg-reader.c", "read_frame_header", "c->v > 4 || c->table > 3)", "c->v > 4 || c->table > 2)", gives],
    ["a progressive frame is refused before its table numbers are read", "jpeg-reader.c", "read_contents", "return read_frame_header(r, marker, data, n);", "return marker == 0xc2 ? 422 : read_frame_header(r, marker, data, n);", gives],
    ["a frame borrows the first table for every component", "jpeg-reader.c", "read_frame_header", "c->table = p[2];", "c->table = 0;", value],
    ["a frame gives every component the first identifier", "jpeg-reader.c", "read_frame_header", "c->id = p[0];", "c->id = data[6];", value],
    ["a progressive frame is read as sequential", "jpeg-reader.c", "read_frame_header", "r->progressive = marker == 0xc2 || marker == 0xca;", "r->progressive = marker == 0xca;", gives],
    ["steps with 16 bits begin with the lower byte", "jpeg-reader.c", "read_quantization", "wide ? read16(p + 1 + 2 * i) :", "wide ? p[1 + 2 * i] | p[2 + 2 * i] << 8 :", keeps],
    ["steps with 16 bits are read as if they had 8", "jpeg-reader.c", "read_quantization", "wide ? read16(p + 1 + 2 * i) : p[1 + i]", "p[1 + i]", keeps],
    ["the first table of a segment is the only one", "jpeg-reader.c", "read_quantization", "\t\tr->quant_known |= 1 << slot;\n\t\tat += size;\n", "\t\tr->quant_known |= 1 << slot;\n\t\treturn 0;\n", gives],
    ["a later table with the same number doesn't count", "jpeg-reader.c", "read_quantization", "\t\t\tr->quant[slot][i] = ", "\t\t\tif (!(r->quant_known >> slot & 1))\n\t\t\t\tr->quant[slot][i] = ", keeps],
    ["a table changes another one", "jpeg-reader.c", "read_quantization", "\t\tr->quant_known |= 1 << slot;\n", "\t\tr->quant_known |= 1 << slot;\n\t\tr->quant[(slot + 1) & 3][63] = 1;\n", keeps],
    ["the last table of steps is refused", "jpeg-reader.c", "read_quantization", "\t\tif (slot > 3 || n - at < size)\n", "\t\tif (slot > 2 || n - at < size)\n", gives],
    ["a progressive scan leaves no bits for later", "jpeg-reader.c", "scan_kind", "s->low = rest[2] & 15;", "s->low = 0;", gives],
    ["a progressive scan takes its last level as its first", "jpeg-reader.c", "scan_kind", "s->first = rest[0];", "s->first = rest[1];", gives],
    ["a sequential scan misses the last frequency", "jpeg-reader.c", "scan_kind", "s->last = 63;\n\t\treturn 0;", "s->last = 62;\n\t\treturn 0;", gives],
    ["a scan cannot leave thirteen bits for later", "jpeg-reader.c", "scan_kind", "return s->low > 13 || (s->high &&", "return s->low > 12 || (s->high &&", gives],

    // Which component gets the new bits
    ["a second scan takes a replacement table for an old component", "jpeg-reader.c", "add_bits_known", "if (c->seen)\n\t\treturn 1;", "if (c->seen && c->table)\n\t\treturn 1;", gives],
    ["a component gets the steps in the order of the file", "jpeg-reader.c", "add_bits_known", "\t\tc->quant[place(j) & 63] = ", "\t\tc->quant[j] = ", keeps],
    ["a component gets the steps of the first table", "jpeg-reader.c", "add_bits_known", " = r->quant[c->table & 3][j];\n", " = r->quant[0][j];\n", keeps],
    ["a component has fewer bits than its scan says", "jpeg-reader.c", "add_bits_known", "\t\tc->precision[j] = s->low;\n", "\t\tc->precision[j] = s->low + 1;\n", keeps],
    ["a later scan of a level is refused", "jpeg-reader.c", "add_bits_known", "\t\tif (s->high != larger(0, c->precision[j])) {\n", "\t\tif (s->high) {\n", "the file breaks a rule"],
    ["a scan chooses a different component from the one named", "jpeg-reader.c", "add_component", "r->component[k].id != id || r->component[k].seen == s->number", "r->component[k].id == id || r->component[k].seen == s->number", gives],
    ["the first block belongs to a different component", "jpeg-reader.c", "add_component", "(Part) { .component = k, .scale = c->scale", "(Part) { .component = (k + 1) & 3, .scale = c->scale", value],
    ["a scan sends every band to its first component", "jpeg-reader.c", "start_scan", "add_component(r, s, p[1 + 2 * i],", "add_component(r, s, p[1],", "the scan gives its band to the named component"],

    ["starting the picture resets the frame's table number", "jpeg-reader.c", "start_picture", "r->space = space_of(r);", "r->space = space_of(r);\n\tr->component[0].table = 0;", writes],
    ["the first scan begins without the steps", "jpeg-reader.c", "first_scan", "\tr->buffered = r->progressive || p[0] < r->components;\n", "\tr->buffered = r->progressive || p[0] < r->components;\n\tr->quant_known = 0;\n", calls("start_scan")],

    // JPEG data inside a TIFF file
    ["TIFF data doesn't get the steps of the file", "jpeg-samples.h", "jpeg_samples_tables", "\tr->pos = 0;\n", "\tr->pos = 0;\n\tr->quant_known = 0;\n", "the data gets the steps of the file"],
];

export const programs = [
    ["the first level is always complete after its first scan", "proofs/memory/jpeg-tables.h", "Spec.JpegTables", "said_dqt.first = low;", "said_dqt.first = 0;"],
    ["a component counts bits of scans that are still to come", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "HasComponent number k frame.channels[j] (result earlier number k j)", "HasComponent number k frame.channels[j] (result segs number k j)"],
    ["the reader begins on the last fill byte before SOI", "proofs/Spec/JpegTableMarkers.lean", "Spec.JpegTableMarkers", "soi : octet f (i - 1) = 0xd8", "soi : octet f (i - 2) = 0xd8"],
    ["the highest table number is refused by the frame check", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "octet data (8 + 3 * i) ≤ 3", "octet data (8 + 3 * i) ≤ 2"],
    ["the band check excludes the highest missing bit", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "b.high ≤ 13 ∧ b.low ≤ 13", "b.high ≤ 13 ∧ b.low ≤ 12"],
    ["the search takes a stuffed FF for a marker", "proofs/Spec/JpegTableMarkers.lean", "Spec.JpegTableMarkers", "code ≠ 0 ∧ code ≠ 0xff ∧ (code < 0xd0", "code ≠ 256 ∧ code ≠ 0xff ∧ (code < 0xd0"],
    ["the last restart code ends a scan", "proofs/Spec/JpegTableMarkers.lean", "Spec.JpegTableMarkers", "code ≠ 0xff ∧ (code < 0xd0 ∨ 0xd7 < code)", "code ≠ 0xff ∧ (code < 0xd0 ∨ 0xd7 ≤ code)"],
    ["the two bytes of a header length are swapped", "proofs/Spec/JpegTableMarkers.lean", "Spec.JpegTableMarkers", "octet f (j + 2) * 256 + octet f (j + 3)", "octet f (j + 3) * 256 + octet f (j + 2)"],
    ["the next search starts inside the payload", "proofs/Spec/JpegTableMarkers.lean", "Spec.JpegTableMarkers", "Headers f (j + 4 + seg.data.size) rest", "Headers f (j + 3 + seg.data.size) rest"],
    ["an AC scan is refused when the first coefficient already has all bits", "proofs/memory/jpeg-tables.h", "Spec.JpegTables", "if (first && said_dqt.first < 0) {", "if (first && said_dqt.first <= 0) {"],
    ["the frame chooses a quantization table from the sampling factors", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "octet data (8 + 3 * j) else 0", "octet data (7 + 3 * j) else 0"],
    ["a scan uses the codes as component identifiers", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "octet data (1 + 2 * i)", "octet data (2 + 2 * i)"],
    ["a band reads its missing bits from the high half", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "low := octet data (n - 1) % 16", "low := octet data (n - 1) / 16"],
    ["a scan changes a component it does not name", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "j < t.count ∧ t.id ∈ scanIds data", "j < t.count ∧ t.id ∉ scanIds data"],
    ["a new table clears the steps already taken by the component", "proofs/Spec/JpegSteps.lean", "Spec.JpegSteps", "(TablesFollowed.jpegSaysTables any t.program)", "(TablesFollowed.jpegSaysTables any (TablesFollowed.jpegSaysFrame any t.program))"],
    ["the photo uses the step array in file order", "proofs/Spec/Jpeg.lean", "Spec.JpegSteps", "down := c.down, steps := rows steps", "down := c.down, steps := steps"],
    ["the lower byte of a step comes first", "proofs/memory/jpeg-tables.h", "Spec.JpegTables", "2 * (uint32_t) any_level] * 256 + data[from + 2 * (uint32_t) any_level + 1]", "2 * (uint32_t) any_level] + data[from + 2 * (uint32_t) any_level + 1] * 256"],
    ["the first table of steps counts, not the last one", "proofs/memory/jpeg-tables.h", "Spec.JpegTables", "if (number == (uint32_t) any_steps && (uint32_t) any_level < 64) {", "if (number == (uint32_t) any_steps && (uint32_t) any_level < 64 && !said_dqt.known) {"],
    ["a scan leaves out its last level", "proofs/memory/jpeg-tables.h", "Spec.JpegTables", "if (first <= any_level && any_level <= last) {", "if (first <= any_level && any_level < last) {"],
];
