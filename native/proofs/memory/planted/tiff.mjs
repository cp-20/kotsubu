// Mistakes in the colors of TIFF files, and in the JPEG files that old tiles become: see ../planted.mjs. Which colors are right isn't
// proven: native/test/samples.c and tiff.c compare them.
import { calls, gives, keeps } from "./reasons.mjs";

const pixels = (what, name, from, to, ...reason) => [what, "tiff-pixels.c", name, from, to, ...reason];
const jpeg = (what, name, from, to, ...reason) => [what, "tiff-jpeg.c", name, from, to, ...reason];

export default [
    ["the promise covers only half the run word suffixes", "tiff-fax.c", "put_code", "sizeof(*runs) << FAX_PAD(code)", "sizeof(*runs) / 2 << FAX_PAD(code)", "writes() of this loop has something that the function may not write"],
    ["two white fax runs accept the same prefix", "tiff-fax.c", "fax_apart", "309, 71, 23", "71, 71, 23", gives],
    ["a shared makeup word begins with the escape code", "tiff-fax.c", "fax_apart", "2056, 2060, 2061", "4111, 2060, 2061", gives],
    ["a right step becomes a left step", "tiff-fax.c", "two_dimensional", "{ 11, 3, 4 }", "{ 11, 3, 2 }", gives],
    ["the code for a pair of runs is used as a pass", "tiff-fax.c", "two_dimensional", "{ 9, 3, RUNS }", "{ 9, 3, PASS }", gives],
    ["the run mark is counted as a bit of the code", "tiff-fax.c", "put_code", "while (code >> bits > 1)", "while (code >> bits > 2)", "the one in front is not part of the word"],
    ["the last suffix of a run code is skipped", "tiff-fax.c", "put_code", "i < 1 << more; i++", "i + 1 < 1 << more; i++", gives],
    ["a run length occupies the next four bits", "tiff-fax.c", "put_code", "runs[first + i] = run << 4 | bits;", "runs[first + i] = run << 5 | bits;", keeps],
    ["the first step in a fax line reads one bit too few", "tiff-fax.c", "put_codes", "c->steps[i] = two_dimensional(i);", "c->steps[i] = two_dimensional(i / 2);", keeps],
    ["a black makeup count uses the white run code", "tiff-fax.c", "put_codes", "put_code(c->runs[color], codes[color][i]", "put_code(c->runs[color], codes[0][i]", keeps],
    ["a terminating word restarts with 64 pixels", "tiff-fax.c", "put_codes", "i < 64 ? i : 64 * (i - 63)", "i < 64 ? 64 + i : 64 * (i - 63)", keeps],
    ["the last shared run always counts as 1792 pixels", "tiff-fax.c", "put_codes", "long_codes[i], 1792 + 64 * i", "long_codes[i], 1792", keeps],
    ["clearing the escape removes a valid run", "tiff-fax.c", "put_codes", "[RAW_CODE << 1 | 1] = 0;", "[(RAW_CODE + 1) << 1] = 0;", keeps],
    ["fax bits are read starting one byte late", "tiff-fax.c", "peek", "const size_t at = z->bit / 8;", "const size_t at = z->bit / 8 + 1;", gives],
    ["the third byte of the fax lookahead repeats the second", "tiff-fax.c", "peek", "in[at + 1] << 8 | in[at + 2]", "in[at + 1] << 8 | in[at + 1]", gives],
    ["the bit behind the last fax byte is a one", "tiff-fax.c", "peek", "(at + 1 < size ? in[at + 1] << 8 : 0);", "(at + 1 < size ? in[at + 1] << 8 : 0x8000);", gives],
    ["a single column of fax data never gets the code table", "tiff-fax.c", "tiff_fax_new", "\tput_codes(z->codes);", "\tif (w != 1) put_codes(z->codes);", "the fax table returns the length and the bits of each run"],
    ["an unused fax prefix starts with an unknown code", "tiff-fax.c", "tiff_fax_new", "z->codes = calloc(1, planned_constant(", "z->codes = malloc(planned_constant(", "both tables start with no code"],
    jpeg("a restart interval can be longer than a full strip", "put_old_file", "if (!interval || (units > 0 && interval > units))", "if (!interval)", "the restart interval fits the strip"),
    pixels("the place of the opacity is forgotten", "tiff_pixels_start", "p->alpha = t->alpha ? t->channels + (t->planar ? 0 : t->skip) : 0;", "p->alpha = 0;"),
    pixels("inks are divided by an opacity of 0", "associated_row", "		if (a)\n			associated_pixel", "		if (1)\n			associated_pixel", calls("associated_pixel")),
    jpeg("a tile can have any width", "join_old_tile", "if (t->part_w > 8192 || t->part_h > 8192 ||", "if (t->part_h > 8192 ||", calls("put_old_file")),
    jpeg("a tile begins behind its place", "join_old_tile", ".front = size, .at = at };", ".front = size, .at = at + 1 };", calls("put_old_file")),
    jpeg("only a part of the pieces is there", "put_old_file", "return data ? data : t->file + p->at;", "return data ? data : t->file + p->at + 1;"),
    jpeg("a tile without a file seems to have one", "join_old_tile", "	*file = NULL;\n", "", gives),
    jpeg("a damaged tile keeps the file that is gone", "join_old_tile", "&p, NULL);\n", "&p, NULL);\n	*file = w.out;\n", gives),
    jpeg("old data without a single byte is joined", "measure_pieces", "413 : p->size ? 0 : 422;", "413 : 0;", gives),
    jpeg("nobody hears that the colors of a JPEG file in a TIFF file are mixed", "read_as_file", "\timg->mixed = from->mixed;\n", "", "it has all that the reader has changed"),
];

export const programs = [
    ["the first white terminating run uses the next word", "tiff-fax.c", "Spec.Fax", "309, 71, 23", "71, 71, 23"],
    ["black makeup for 1728 uses the preceding code", "tiff-fax.c", "Spec.Fax", "8282, 8283, 8292, 8293", "8282, 8283, 8292, 8292"],
    ["the two longest makeup words change places", "tiff-fax.c", "Spec.Fax", "4124, 4125, 4126, 4127", "4124, 4125, 4127, 4126"],
    ["makeup above 1728 reads a color of its own", "proofs/memory/fax-words.h", "Spec.Fax", "< 91 ? codes", "< 92 ? codes"],
    ["the shared run table begins one place late", "proofs/memory/fax-words.h", "Spec.Fax", "long_codes[(i) - 91]", "long_codes[(i) - 90]"],
    ["the fax reader reverses black and white", "proofs/memory/fax-words.h", "Spec.Fax", "codes[color][i]", "codes[1u - (color)][i]"],
    ["fax makeup starts a run at zero", "proofs/memory/fax-words.h", "Spec.Fax", "((i) - 63u) * 64u", "((i) - 64u) * 64u"],
    ["the last terminating code counts as makeup", "proofs/memory/fax-words.h", "Spec.Fax", "< 64 ? (i)", "< 63 ? (i)"],
    ["the run occupies the low part of a fax entry", "proofs/memory/fax-words.h", "Spec.Fax", "16u * (unsigned) (run) + (unsigned) (n)", "16u * (unsigned) (n) + (unsigned) (run)"],
    ["the first bit of a fax prefix is missing", "proofs/memory/fax-words.h", "Spec.Fax", "((1u << (n)) +", "((0u << (n)) +"],
    ["a fax prefix reads an extra bit", "proofs/memory/fax-words.h", "Spec.Fax", "(FAX_BITS - (n))", "(FAX_BITS - (n) - 1u)"],
    ["an exact vertical step moves right", "proofs/memory/fax-words.h", "Spec.Fax", "FAX_ENTRY(3, 1)", "FAX_ENTRY(4, 1)"],
    ["horizontal and pass codes are confused", "proofs/memory/fax-words.h", "Spec.Fax", "FAX_ENTRY(7, 3)", "FAX_ENTRY(8, 3)"],
    ["the leftmost vertical step consumes six bits", "proofs/memory/fax-words.h", "Spec.Fax", "FAX_ENTRY(0, 7)", "FAX_ENTRY(0, 6)"],
    ["the extension prefix becomes a vertical step", "proofs/memory/fax-words.h", "Spec.Fax", "FAX_ENTRY(0, 7) : 0u", "FAX_ENTRY(0, 7) : 49u"],
];
