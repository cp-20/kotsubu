// Real mistakes in readers, writers and animations that were repaired after version 0.3.0, put back into the code of today: [what, file, commit of the repair, before, after]. More
// pairs of [file, before, after] can follow. Do the properties find them? `node test/properties/planted.mjs --past`. What isn't here can't be put back, or needs a lack of memory.
const pixels = "tiff-pixels.c", tags = "tiff-tags.c", webp = "webp.c";
const associated = "((t)->alpha == TIFF_ASSOCIATED && ((t)->colors == TIFF_GRAY || (t)->colors == TIFF_RGB))";
/** These have an example of their own in examples.mjs, so the search has to find them with it, before any random one. When a limit gets looser, an example can lose its use, and nobody would notice. */
export const fixed = [
    "animation: a changed color reaches only a part of the next 2 × 2 pixels",
    "animation: planes take two rows for each new one, and pixels take all", "animation: two rows stand for all that a new one covers",
    "animation: planes forget what the frames before them left out",
    "animation: two rows that change in opposite directions stay as a line",
];

export default [
    /* Readers: TIFF */
    ["TIFF: the levels of black and white don't count for RGB", "tiff-tags.h", "e6537bfd4", "#define TIFF_RGB_RANGE(t) (", "#define TIFF_RGB_RANGE(t) (0 && "],
    ["TIFF: the range of inks doesn't count", tags, "e6537bfd4", "t->colors == TIFF_CMYK ? TAG_DOT_RANGE : TAG_BLACK_WHITE", "TAG_BLACK_WHITE"],
    ["TIFF: a dark palette has 8 bits", pixels, "aff64ffe6", "p->palette[i] |= ((v + 128) / 257) << (16 - 8 * k);",
        "uint32_t most = 0;\n\t\t\tfor (uint32_t j = 0; j < 3 * count; j++)\n\t\t\t\tif (tiff_integer(t, t->palette, j) > most)\n\t\t\t\t\tmost = tiff_integer(t, t->palette, j);\n\t\t\tp->palette[i] |= (v >> (most < 256 ? 0 : 8) & 255) << (16 - 8 * k);"],
    ["TIFF: planes of colors with fewer samples are refused", tags, "47e7fce2d", "\tif (t->planar) {\n\t\tt->sub_x = x;", "\tif (t->planar) {\n\t\treturn 415;\n\t\tt->sub_x = x;"],
    ["TIFF: L* without colors is refused", tags, "7e1fe1d62", "t->colors = first == 1 ? TIFF_LIGHTNESS : TIFF_LAB;\n\t\tt->channels = first == 1 ? 1 : 3;", "t->colors = TIFF_LAB;"],
    ["TIFF: weights of colors close to the usual ones don't count", tags, "07020515f", "(float) tiff_real(t, t->luma, i) == luma[i]", "__builtin_fabsf((float) tiff_real(t, t->luma, i) - luma[i]) < 1e-3f"],
    ["TIFF: fax data can't have uncompressed runs", "tiff-fax.c", "46f600f19", "uncompressed(z, in, size, at, RAW_RUN)", "-1", ["tiff-fax.c", "uncompressed(z, in, size, from, RAW_STEP)", "-1"]],
    ["TIFF: old lossless JPEG data counts as lossy", tags, "2be53ff07", "TAG_JPEG_PROC), 1) == 14", "TAG_JPEG_PROC), 1) == 0"],
    ["TIFF: inks with 16 bits are refused", tags, "421d8279d", "t->bits <= 16 && !t->real", "t->bits <= 8 && !t->real"],
    ["TIFF: inks and L*a*b* lose their opacity as light", pixels, "42b45bb73", "t->colors != TIFF_GRAY && t->colors != TIFF_RGB && t->colors != TIFF_YCC)", "t->colors == TIFF_PALETTE)", [pixels, "p->early = p->associated && (p->wide ||", "p->early = p->associated && ((p->wide && t->colors <= TIFF_RGB) ||"]],
    ["TIFF: old tiles become one JPEG file", "tiff-jpeg.c", "42b45bb73", "t->compression == TIFF_OLD_JPEG && !t->planar && t->part_w != t->w", "0 && t->compression == TIFF_OLD_JPEG", ["tiff-jpeg.c", "if (t->part_w != t->w)\n\t\t\treturn 415;", ""]],
    ["TIFF: close levels of black and white are the same float", pixels, "42b45bb73", "const double black = unit * tiff_real(t, range, first + ink), white = unit * tiff_real(t, range, first + !ink);",
        "const float black = unit * tiff_real(t, range, first + ink), white = unit * tiff_real(t, range, first + !ink);", [pixels, "\t\t\tlimits[i] = tiff_real(t, t->black_white, i);", "\t\t\tlimits[i] = (float) tiff_real(t, t->black_white, i);"]],
    ["TIFF: the colors of a palette lose bits before their opacity", pixels, "17b9fec60", "t->colors != TIFF_GRAY && t->colors != TIFF_RGB && t->colors != TIFF_YCC)", "t->colors != TIFF_GRAY && t->colors != TIFF_RGB && t->colors != TIFF_YCC && t->colors != TIFF_PALETTE)"],
    ["TIFF: 16 bits become 8 before the opacity", "tiff-tags.h", "01cc15c6e", associated, `((t)->bits == 32 && ${associated})`],
    ["TIFF: floating point becomes 8 bits before the opacity", "tiff-tags.h", "334feb8d8", associated, `(!(t)->real && ${associated})`],
    /* Readers: JPEG and PNG */
    ["JPEG: two samples for three pixels are refused", "jpeg-reader.c", "92f88cf10", "\tread_factors(r);\n\treturn 0;", "\tread_factors(r);\n\tfor (int i = 0; i < r->components; i++)\n\t\tif (r->most_h % r->component[i].h || r->most_v % r->component[i].v)\n\t\t\treturn 415;\n\treturn 0;"],
    ["JPEG: lossless files with arithmetic coding are refused", "jpeg-reader.c", "9a77546dc", "\tcase 0xcb:\n\t\treturn read_frame_header(r, marker, data, n);", "\t\treturn read_frame_header(r, marker, data, n);\n\tcase 0xcb:"],
    ["JPEG: a profile behind the last scan takes the place of the first one", "jpeg-reader.c", "1a338ada8", "\t\t\tif (!profiles)\n\t\t\t\tprofile = at;", "\t\t\tprofile = at;"],
    ["PNG: an empty chunk is the last one with data", "png-reader.c", "f1a102754", "chunk_type(chunk + next) == IDAT && big32(chunk + next);", "chunk_type(chunk + next) == IDAT;"],
    /* Writers */
    ["WebP: the first pixel of a drawing is opaque", "vp8l-any.c", "7b252b2fe", "opaque = ty || p[0] >> 24 == 255;", "opaque = 1;"],
    ["JPEG: the mean of a square has any step", "jpeg-writer.c", "a30da7d05", "i ? 255 : color && !halved ? 151 : 152", "255"],
    ["JPEG: squares can lose any wave", "jpeg-writer.c", "a979ef32f", "extra = left_out(color, quality, halved) / 100.;", "extra = 1e6;", ["jpeg-writer.c", "smaller(smaller(step, most), i ? 255 : color && !halved ? 151 : 152)", "smaller(step, i ? 255 : color && !halved ? 151 : 152)"], ["jpeg-writer.c", "return square_stays(x, kept, wanted, d);", "return 1;"]],
    ["JPEG: what is behind white and black makes a square brighter", "jpeg-writer.c", "ac45e6f57", "return square_stays(x, kept, wanted, d);", "return 1;"],
    ["WebP: hidden colors count when choosing the kind of file", "codecs.c", "ca0088273", "if (!(pixel >> 24)) {\n\t\t\t\t\tzero = count_clear;", "if (!pixel) {\n\t\t\t\t\tzero = count_clear;"],
    ["WebP: hidden colors have their own places in the palette", "vp8l.c", "80e364eca", "v->clear_below = ignore_hidden ? 1u << 24 : 0;", "v->clear_below = 0;"],
    ["WebP: hidden colors change the drawing encoder", webp, "af44e0780", "if (hidden && !img->lossless", "if (0 && !img->lossless"],
    ["WebP: hidden colors change the guess of both sizes", webp, "af44e0780", "if (guess.hidden && ", "if (0 && "],
    ["resize: hidden colors choose the filter", "codecs.c", "a0995247f", "matches += (!at[3] && !at[7]) || !memcmp", "matches += !memcmp"],
    ["resize: opaque colors next to hidden ones get rounded twice", "resize.c", "e5ff50924", "wasm_v128_any_true(hidden) ? MASKED : HIDDEN;", "wasm_v128_any_true(hidden) ? TRANSLUCENT : HIDDEN;"],
    ["resize: the second row is compared with what the picture before has left", "repeats.h", "after 09cecbd6c", "const int known = y > from || r->held == y;", "const int known = 1;", ["repeats.h", "!known ? row : y == from", "!y ? row : y == from"], ["repeats.h", "const int there = same && r->held == from;", "const int there = same;"]],
    /* Animations */
    ["animation: the edges of a lossy frame cut colors", webp, "4c88835b2", "const int border = !first && cuts_pixels(img->frame, w, h, r, p->clear, step);", "const int border = 0;",
        [webp, "\tconst int border = m->frames && (cuts_color(", "\tconst int border = 0 && (cuts_color("]],
    ["animation: empty groups borrow a color across the edge", webp, "a5443b3a6", "return clear && (\n", "return 0 && (\n"],
    ["animation: a frame can begin in an empty row of groups", webp, "b9c9af4ce", "\tTintSum whole_first = first, whole_second = second;", "\tif (!first.alpha || !second.alpha)\n\t\treturn 0;\n\tTintSum whole_first = first, whole_second = second;"],
    ["animation: a changed color of a GIF file stays next to its group", "gif-planes.c", "c324f4791", "\tspread_colors(p, first, end);", ""],
    ["animation: hidden colors count as changes", "shrink.c", "6ad08d093", "put(dst + x, seen_color(wasm_v128_load(src + x)), at, same, c)", "put(dst + x, wasm_v128_load(src + x), at, same, c)",
        ["shrink.c", "put(old, seen_color(wasm_v128_load(new)), at, same, c)", "put(old, wasm_v128_load(new), at, same, c)"], ["complete/codec.c", "if (img->filter && !img->resized && !marks) {", "if (0) {"]],
    ["animation: red and green pixels change places without notice", "shrink.c", "591ad493c", "wasm_i32x4_max(most_video(change_of(now[0], old[0])), most_video(change_of(now[1], old[1])))", "wasm_i32x4_max(light_of(change_of(now[0], old[0])), light_of(change_of(now[1], old[1])))",
        ["shrink.c", "wasm_i32x4_max(most_video(change_of(now[2], old[2])), most_video(change_of(now[3], old[3])))", "wasm_i32x4_max(light_of(change_of(now[2], old[2])), light_of(change_of(now[3], old[3])))"], ["shrink.c", "most_video(pairs)", "tints_only(pairs)"],
        ["shrink.c", "/* How far the brightness or a color of four changes goes at most */\n", "INLINE vec light_of(Change c) { return video_of(c, PAIR16(802, 2104), PAIR16(4130, 0)); }\nINLINE vec tints_only(Change c) { return wasm_i32x4_max(video_of(c, PAIR16(3598, -1214), PAIR16(-2384, 0)), video_of(c, PAIR16(-585, 3598), PAIR16(-3013, 0))); }\n/* How far the brightness or a color of four changes goes at most */\n"]],
    ["animation: colors have 16 levels at each quality", "shrink.c", "after 1da3cce00", "s->step <= FINE_STEP ? 4 : s->step <= USUAL_STEP ? 8 : 16", "16"],
    ["animation: stripes of a GIF file appear without notice", "gif-planes.c", "e37a8ab3f", "wasm_v128_or(wasm_v128_or(wide, lines), wasm_i32x4_lt(wasm_v128_load(s->sums), wasm_i32x4_abs(sums)))", "wasm_i32x4_lt(wasm_v128_load(s->sums), wasm_i32x4_abs(sums))"],
    ["animation: two rows that change in opposite directions stay as a line", "shrink.c", "a8c6165bd", "return has_line(l, now, old) || any_too_far(l, now, old);", "return any_too_far(l, now, old);",
        ["gif-planes.c", "wasm_v128_or(wasm_v128_or(wide, lines), wasm_i32x4_lt(", "wasm_v128_or(wide, wasm_i32x4_lt("]],
    ["animation: a changed color reaches only a part of the next 2 × 2 pixels", "shrink.c", "after 8782ccbfa", "across = beside | (beside >> 1 & 0x5555) | (beside << 1 & 0xaaaa);", "across = beside;"],
    ["animation: planes take two rows for each new one, and pixels take all", "gif-planes.c", "after 238020208", "y = areas_axis(h, out_h, ROWS_MOST);", "y = h > 2 * out_h ? (Areas) { .src = h, .dst = out_h, .points = 2, .whole = 127, .most = ROWS_MOST } : areas_axis(h, out_h, ROWS_MOST);"],
    ["animation: two rows stand for all that a new one covers", "areas.h", "after 238020208", "AREA_ROWS = 64", "AREA_ROWS = 2"],
    ["animation: planes forget what the frames before them left out", "gif.c", "after 33f8d6f21", "\tif (shown)\n", "\tif (0 && shown)\n"],
    ["animation: the result has the background color of the source", webp, "1b0a5a178", "\"ANIM\", ANIM_CHUNK_SIZE), 0);", "\"ANIM\", ANIM_CHUNK_SIZE), past_background);", [webp, "\n#include \"webp-choice.h\"", "\n#include \"webp-choice.h\"\nextern uint32_t past_background;"],
        ["webp-file.c", "\t\t\tf->plays = little16(data + c.data.at + 4);", "\t\t\tf->plays = little16(data + c.data.at + 4);\n\t\t\tpast_background = little32(data + c.data.at);"], ["webp-file.c", "\nenum { LOSSY = ", "\nuint32_t past_background;\nenum { LOSSY = "]],
];
