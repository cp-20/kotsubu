// Mistakes in drawing and counting WebP and PNG frames, including the reference programs. See ../planted.mjs.
import { calls, gives, value } from "./reasons.mjs";

const once = "each frame counts once", place = "it counts with its own place and end", right = "the frame has the right place and the right end", starts = "the frame begins at the right place", all = "all frames count";
// The promise of apng_count() is in another file, so CBMC says this in its own words.
const loop = /keeps\(\) isn't true after a pass|Check invariant after step for loop/;
const webp = "		count_frame(sum, f.place, f.gone);\n", apng = "		count_frame(sum, f.rect, f.gone);\n";

export default [
    // Without marks only the first WebP frame can be drawn in a different order from RGBA.
    ["a WebP canvas loses the requested color order", "webp-animation.c", "webp_open", ".rgba = rgba", ".rgba = 0", gives],
    ["a PNG canvas loses the requested color order", "apng.c", "apng_open", ".rgba = rgba", ".rgba = 0", gives],
    ["the reader reverses the requested color order", "complete/codec.c", "animation_open", "webp_open(a, src, len, rgba)", "webp_open(a, src, len, !rgba)", gives],
    ["a movie opens without requesting RGBA", "complete/codec.c", "movie_open", "animation_open(a, src, len, 1)", "animation_open(a, src, len, 0)", calls("check_animation")],
    ["the still reader skips the first frame without marks", "complete/codec.c", "read_animation", "first_frame(&a, img) :", "(a.index = !!a.frames, first_frame(&a, img)) :", calls("animation_next")],
    ["the next frame begins at one without marks", "complete/codec.c", "animation_next", "return a->is_png ? apng_next", "a->index = !!a->frames;\n\treturn a->is_png ? apng_next", calls("webp_next")],
    ["a WebP animation blends its first frame without marks", "webp-animation.c", "webp_next", "const int alone = a->index == 0 || (full", "const int alone = (full", calls("draw_webp")],

    ["the place of a WebP frame isn't doubled", "webp-file.c", "webp_frame", ".y = 2 * little24(d + 3) }", ".y = little24(d + 3) }", starts],
    ["the blend flag of a WebP frame says that it goes away", "webp-file.c", "webp_frame", ".gone = d[15] & 1 };", ".gone = d[15] & 2 };", starts],
    ["the first WebP frame is skipped", "webp-file.c", "webp_file", "			f->next = start;", "			f->next = at;"],
    ["a WebP frame without a picture is skipped", "webp-file.c", "webp_frame", "	if (c.data.size < 16)\n		return 422;\n", "	if (c.data.size < 16)\n		return webp_chunk(data, &f->next, f->end, &c) <= 0 || c.data.size < 16 ? 422 : 0;\n", value],
    ["the canvas of a WebP file has its size turned", "webp-file.c", "webp_file", "		f->w = 1 + little24(d + 4);\n		f->h = 1 + little24(d + 7);", "		f->h = 1 + little24(d + 4);\n		f->w = 1 + little24(d + 7);", "the first VP8X chunk has the size of the canvas"],
    ["WebP frames with 7 rows don't count", "webp-animation.c", "webp_count", webp, "		if (f.place.h != 7)\n	" + webp],
    ["WebP frames with 7 rows count twice", "webp-animation.c", "webp_count", webp, webp + "		if (f.place.h == 7)\n	" + webp, once],
    ["each WebP frame counts as if it stays", "webp-animation.c", "webp_count", webp, webp.replace("f.gone", "0"), place],
    ["the last WebP frame doesn't count", "webp-animation.c", "webp_count", "i < a->frames && i < MOST_FRAMES", "i < a->frames - 1 && i < MOST_FRAMES", all],
    ["a WebP canvas can't have 7 rows", "webp-animation.c", "webp_open", "	if (!acceptable(a->w, a->h, MOST_CANVAS))", "	if (a->h == 7 || !acceptable(a->w, a->h, MOST_CANVAS))", value],

    ["the place of a PNG frame is turned", "apng.c", "read_frame", "f->rect = (Rect) { x, y, w, h };", "f->rect = (Rect) { x, x < down - h ? x : y, w, h };", right],
    ["a PNG frame that brings back what was there stays", "apng.c", "read_frame", "	f->gone = p[24];", "	f->gone = p[24] & 1;", right],
    ["the first PNG frame is skipped if it is the still picture", "apng.c", "read_start", "a->png.at = control ? control : at;", "a->png.at = at;", value],
    ["a PNG file has one frame more", "apng.c", "read_control", "	a->frames = frames < 1 << 30 ? frames : 1 << 30;", "	a->frames = frames < 1 << 30 ? frames + 1 : 1 << 30;", "the file has so many frames"],
    ["the canvas of a PNG file is one column wider", "apng.c", "apng_open", "	a->w = a->file_w = w;", "	a->w = a->file_w = w < 8192 && h < 200 ? w + 1 : w;", "the canvas has the right size"],
    ["PNG frames with 7 rows don't count", "apng.c", "apng_count", apng, "		if (f.rect.h != 7)\n	" + apng, loop],
    ["PNG frames with 7 rows count twice", "apng.c", "apng_count", apng, apng + "		if (f.rect.h == 7)\n	" + apng, once],
    ["the last PNG frame doesn't count", "apng.c", "apng_count", "i < a->frames && i < MOST_FRAMES", "i < a->frames - 1 && i < MOST_FRAMES", all],
];

/** For lean.mjs: is the program itself wrong? */
export const programs = [
    ["the size of a WebP chunk has only 24 bits", "proofs/memory/webp-walk.h", "Spec.WebpCounted", "size = WEBP_FOUR(data, now.at + 4);", "size = WEBP_THREE(data, now.at + 4);"],
    ["the picture of a WebP frame is the last one", "proofs/memory/webp-walk.h", "Spec.WebpCounted", ".picture = now.picture == 0 && (", ".picture = ("],
    ["a WebP frame counts with a place that isn't doubled", "proofs/memory/webp-walk.h", "Spec.WebpCounted", "x == (int) (2 * WEBP_THREE(chunk, 8))", "x == (int) WEBP_THREE(chunk, 8)"],
    ["a WebP frame goes away if another flag is set", "proofs/memory/webp-walk.h", "Spec.WebpCounted", "chunk[23] % 2 == 0", "chunk[23] % 4 == 0"],
    ["a lossy picture has all bits of its size", "proofs/memory/webp-walk.h", "Spec.WebpCounted", "w == (int) (WEBP_TWO(chunk, 14) % 16384)", "w == (int) WEBP_TWO(chunk, 14)"],
    ["the walk through a PNG file goes on behind its end", "proofs/memory/apng-walk.h", "Spec.ApngCounted", " || name == APNG_NAMED_IEND)", ")"],
    ["the place of a PNG frame is turned", "proofs/memory/apng-walk.h", "Spec.ApngCounted", "x == (int) APNG_FOUR(chunk, 20) && y == (int) APNG_FOUR(chunk, 24)", "y == (int) APNG_FOUR(chunk, 20) && x == (int) APNG_FOUR(chunk, 24)"],
    ["only the background takes a PNG frame away", "proofs/memory/apng-walk.h", "Spec.ApngCounted", "(gone == 0) == (chunk[32] == 0)", "(gone == 0) == (chunk[32] != 1)"],
];
