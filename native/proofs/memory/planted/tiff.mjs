// Mistakes in the colors of TIFF files, and in the JPEG files that old tiles become: see ../planted.mjs. Which colors are right isn't
// proven: native/test/samples.c and tiff.c compare them.
import { calls, gives } from "./reasons.mjs";

const pixels = (what, name, from, to, ...reason) => [what, "tiff-pixels.c", name, from, to, ...reason];
const jpeg = (what, name, from, to, ...reason) => [what, "tiff-jpeg.c", name, from, to, ...reason];

export default [
    ["an unused fax prefix starts with an unknown code", "tiff-fax.c", "tiff_fax_new", "z->codes = calloc(1, planned_constant(", "z->codes = malloc(planned_constant(", "both tables start with no code"],
    jpeg("a restart interval can be longer than a full strip", "put_old_file", "if (!interval || (units > 0 && interval > units))", "if (!interval)", "the restart interval fits the strip"),
    pixels("the place of the opacity is forgotten", "tiff_pixels_start", "p->alpha = t->alpha ? t->channels + (t->planar ? 0 : t->skip) : 0;", "p->alpha = 0;"),
    pixels("inks are divided by an opacity of 0", "associated_row", "		if (a)\n			associated_pixel", "		if (1)\n			associated_pixel", calls("associated_pixel")),
    jpeg("a tile can have any width", "join_old_tile", "if (t->part_w > MOST_SAMPLES || t->part_h > MOST_SAMPLES ||", "if (t->part_h > MOST_SAMPLES ||", calls("put_old_file")),
    jpeg("a tile begins behind its place", "join_old_tile", ".front = size, .at = at };", ".front = size, .at = at + 1 };", calls("put_old_file")),
    jpeg("only a part of the pieces is there", "put_old_file", "return data ? data : t->file + p->at;", "return data ? data : t->file + p->at + 1;"),
    jpeg("a tile without a file seems to have one", "join_old_tile", "	*file = NULL;\n", "", gives),
    jpeg("a damaged tile keeps the file that is gone", "join_old_tile", "&p, NULL);\n", "&p, NULL);\n	*file = w.out;\n", gives),
    jpeg("old data without a single byte is joined", "measure_pieces", "413 : p->size ? 0 : 422;", "413 : 0;", gives),
    jpeg("nobody hears that the colors of a JPEG file in a TIFF file are mixed", "read_as_file", "\timg->mixed = from->mixed;\n", "", "it has all that the reader has changed"),
    jpeg("a TIFF strip returns its planes in place of pixels", "tiff_jpeg_part", "*pixels = one.frame;", "*pixels = one.planes;", gives),
];
