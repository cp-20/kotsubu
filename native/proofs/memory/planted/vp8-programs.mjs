// Mistakes in the programs which say what the reader of lossy WebP files has to do, with the module of Lean that has to refuse each one: see ../planted.mjs
const levels = "proofs/memory/vp8.h", modes = "proofs/memory/vp8-modes.h", header = "proofs/memory/vp8-header.h";

export default [
    ["two places have each other's probabilities", levels, "Spec.Vp8Same", "vp8_says_bands[16] = { 0, 1, 2, 3, 6, 4, 5,", "vp8_says_bands[16] = { 0, 1, 2, 3, 6, 5, 4,"],
    ["a level of 2 counts like 1 for the next one", levels, "Spec.Vp8Same", "said_size.least > 1 ? 2 : 1", "said_size.least > 2 ? 2 : 1"],
    ["a block can end behind a zero", levels, "Spec.Vp8Same", "said.status = context ? VP8_COMPLETE : VP8_WRONG;", "said.status = VP8_COMPLETE;"],
    ["the sign is the wrong way around", levels, "Spec.Vp8Same", "one ? -said_size.least : said_size.least", "one ? said_size.least : -said_size.least"],
    ["one probability of large levels is wrong", levels, "Spec.Vp8Same", "254, 254, 243, 230, 196, 177, 153", "254, 254, 243, 230, 196, 177, 154"],
    ["the blocks above are the wrong ones", levels, "Spec.Vp8SameRows", "((full) >> 24 & 0x154)", "((full) >> 22 & 0x154)"],
    ["the macroblock on the left has no block of first levels", levels, "Spec.Vp8SameRows", "#define VP8_LEFT(full) (((full) & 1) + ", "#define VP8_LEFT(full) ("],
    ["the last block of first levels is forgotten", levels, "Spec.Vp8SameRows", "((large) ? (full) : ((before) & 1) | ((full) & ~1ull))", "(full)"],
    ["the levels above are those of the column before", levels, "Spec.Vp8SameRows", "\tif (x == any_column)\n\t\tsaid_rows.above", "\tif (x == any_column + 1)\n\t\tsaid_rows.above"],
    ["the contexts ignore the left side", levels, "Spec.Vp8SameRows", "\tsaid_rows.outside = above + left;", "\tsaid_rows.outside = above;"],
    ["the fourth bool of a small mode is the wrong way around", modes, "Spec.Vp8SameSmall", ".question = one ? 6 : 4", ".question = one ? 4 : 6"],
    ["the modes above and on the left are exchanged", modes, "Spec.Vp8SameModes", "[vp8_square_above()][vp8_square_left()]", "[vp8_square_left()][vp8_square_above()]"],
    ["a large mode has the wrong next bool", modes, "Spec.Vp8SameModes", "one ? VP8_H_OR_TM : VP8_DC_OR_V", "one ? VP8_DC_OR_V : VP8_H_OR_TM"],
    ["the modes below a macroblock are those on its right", modes, "Spec.Vp8SameModeRows", "VP8_COPY_EDGE(said_row.top, said_squares.up)", "VP8_COPY_EDGE(said_row.top, said_squares.side)"],
    ["a macroblock begins with the modes of the one before", modes, "Spec.Vp8SameModeRows", "\tsaid_squares.count = 0;\n", "\tsaid_squares.count = 1;\n"],
    ["a map without a number has the probability 0", header, "Spec.Vp8SameSegments", "said_probs.segment[2] = 255;", "said_probs.segment[2] = 0;"],
    ["the levels of segments have 7 bits", header, "Spec.Vp8SameSegments", "q == SEG_LEVEL ? 6 :", "q == SEG_LEVEL ? 7 :"],
    ["the level of a segment is always added to that of the picture", header, "Spec.Vp8SameSettings", "said_segments.level[VP8_FILTER_INDEX / 2] + (said_segments.absolute ? 0 : level)", "said_segments.level[VP8_FILTER_INDEX / 2] + level"],
    ["an edge is rough from 16", header, "Spec.Vp8SameSettings", "(level) >= 15 ? 2", "(level) >= 16 ? 2"],
    ["the mean color has steps up to 127", header, "Spec.Vp8SameSettings", "said_quant.changes[3], 117)", "said_quant.changes[3], 127)"],
    ["the usual probabilities are those of the next context", header, "Spec.Vp8SameChances", "said_chances.row / 3 % 8][said_chances.row % 3]", "said_chances.row / 3 % 8][(said_chances.row + 1) % 3]"],
    ["the size of a partition begins with its highest byte", header, "Spec.Vp8SameHeader", "data[at] + 256 * data[at + 1] + 65536 * data[at + 2]", "data[at + 2] + 256 * data[at + 1] + 65536 * data[at]"],
    ["the last partition can be empty", header, "Spec.Vp8SameHeader", "if (i == said_parts.last && !n)", "if (i == said_parts.last + 1 && !n)"],
    ["a hidden frame is accepted", header, "Spec.Vp8SameHeader", "((p)[0] & 25) != 16", "((p)[0] & 9) != 0"],
];
