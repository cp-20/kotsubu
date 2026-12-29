// Mistakes in what reads the rows of lossless WebP pictures, of transparency, and of all WebP pictures, see ../planted.mjs
import { calls, gives } from "./reasons.mjs";

const lossless = "vp8l-reader.c", transparency = "alpha-reader.c", webp = "webp-reader.c";
export default [
    // Which rows repeat the one before them?
    ["rows can also repeat if there is a prediction", lossless, "note_tiles", "\t\t\tr->alone = 0;\n", "\t\t\tr->alone = 1;\n", gives],
    ["nobody notes where the tiles begin if there are no transforms", lossless, "vp8l_open", "\tnote_tiles(r);\n", "\tif (r->count)\n\t\tnote_tiles(r);\n", gives],
    ["the first rows of a picture can repeat some in front of it", lossless, "find_repeats", "if ((r->y + i) % r->tile_rows && (rows", "if ((rows", gives],
    ["the newest row is the one behind the last", lossless, "vp8l_rows", "rows + start_of_row(n - 1, *stride)", "rows + start_of_row(n, *stride)", calls("start_of_row")],
    ["repeated rows are the one behind the newest", lossless, "vp8l_rows", "return r->newest;", "return r->newest + r->stride;", gives],
    ["rows are still to come after they were given", lossless, "vp8l_rows", "\tr->ready -= n;\n", "", gives],
    // Transparency
    ["the last rows are copied as if there were 16", transparency, "next_levels", "memcpy(levels, rows, product(count, w));", "memcpy(levels, rows, product(VP8L_MOST_ROWS, w));", "memcpy source region readable"],
    ["each read takes 16 rows of the rest", transparency, "next_levels", "\ta->left -= count;\n", "\ta->left -= VP8L_MOST_ROWS;\n", gives],
    ["the first row is the last one of the call before", transparency, "alpha_rows", "return a->levels + a->w;", "return a->levels;", gives],
    // Pictures
    ["nobody hears that rows repeat", webp, "webp_rows", "\t\tr->step = (int) stride;\n", "\t\t(void) stride;\n", gives],
    ["lossless rows count as one", webp, "webp_rows", "\t\tif (rows)\n\t\t\tr->y += *count;\n", "\t\tif (rows)\n\t\t\tr->y++;\n", gives],
];
