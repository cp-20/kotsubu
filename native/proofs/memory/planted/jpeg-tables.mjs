// Mistakes in the steps of a JPEG file, and in the program which says what they are, see ../planted.mjs
export default [
    ["steps with 16 bits begin with the lower byte", "jpeg-reader.c", "read_quantization", "wide ? read16(p + 1 + 2 * i) :", "wide ? p[1 + 2 * i] | p[2 + 2 * i] << 8 :"],
    ["steps with 16 bits are read as if they had 8", "jpeg-reader.c", "read_quantization", "wide ? read16(p + 1 + 2 * i) : p[1 + i]", "p[1 + i]"],
    ["the first table of a segment is the only one", "jpeg-reader.c", "read_quantization", "\t\tr->quant_known |= 1 << slot;\n\t\tat += size;\n", "\t\tr->quant_known |= 1 << slot;\n\t\treturn 0;\n"],
    ["a later table with the same number doesn't count", "jpeg-reader.c", "read_quantization", "\t\t\tr->quant[slot][i] = ", "\t\t\tif (!(r->quant_known >> slot & 1))\n\t\t\t\tr->quant[slot][i] = "],
    ["a table changes another one", "jpeg-reader.c", "read_quantization", "\t\tr->quant_known |= 1 << slot;\n", "\t\tr->quant_known |= 1 << slot;\n\t\tr->quant[(slot + 1) & 3][63] = 1;\n"],
    ["the last table of steps is refused", "jpeg-reader.c", "read_quantization", "\t\tif (slot > 3 || n - at < size)\n", "\t\tif (slot > 2 || n - at < size)\n"],
    ["a component gets the steps in the order of the file", "jpeg-reader.c", "add_bits_known", "\t\tc->quant[place(j) & 63] = ", "\t\tc->quant[j] = "],
    ["a component gets the steps of the first table", "jpeg-reader.c", "add_bits_known", " = r->quant[c->table & 3][j];\n", " = r->quant[0][j];\n"],
    ["a component has fewer bits than its scan says", "jpeg-reader.c", "add_bits_known", "\t\tc->precision[j] = s->low;\n", "\t\tc->precision[j] = s->low + 1;\n"],
    ["a later scan of a level is refused", "jpeg-reader.c", "add_bits_known", "\t\tif (s->high != larger(0, c->precision[j])) {\n", "\t\tif (s->high) {\n"],
    ["TIFF data doesn't get the steps of the file", "jpeg-samples.h", "jpeg_samples_tables", "\tr->pos = 0;\n", "\tr->pos = 0;\n\tr->quant_known = 0;\n"],
    ["the first scan begins without the steps", "jpeg-reader.c", "first_scan", "\tr->buffered = r->progressive || p[0] < r->components;\n", "\tr->buffered = r->progressive || p[0] < r->components;\n\tr->quant_known = 0;\n"],
];

export const programs = [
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
