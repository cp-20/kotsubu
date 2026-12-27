// Mistakes in the scan of a GIF file and in the loop over its frames: see ../planted.mjs. Most of them break several promises.
import { calls, value } from "./reasons.mjs";

const scan = (what, name, from, to, ...reason) => [what, "gif.c", name, from, to, ...reason];

export default [
    scan("every file has a global table", "scan_gif", "	if (p[10] & 128)\n", "	if (1)\n"),
    scan("the global table has half its size", "scan_gif", "s->pos += 6u << (p[10] & 7);", "s->pos += 3u << (p[10] & 7);"),
    scan("the scan begins one byte too early", "scan_gif", "s->pos = 13;", "s->pos = 12;"),
    scan("an animation without a number plays for ever", "scan_gif", "	s->plays = 1;\n", "	s->plays = 0;\n"),
    scan("the sides of the screen are exchanged", "scan_gif", "dimensions(img, little16(p + 6), little16(p + 8))", "dimensions(img, little16(p + 8), little16(p + 6))"),
    scan("the frames count for a canvas with exchanged sides", "scan_gif", "{ .w = img->source_w, .h = img->source_h, .out_w", "{ .w = img->source_h, .h = img->source_w, .out_w"),
    scan("the scan goes on after its end", "scan_gif", "if (ended >= 0)", "if (ended > 0)"),
    scan("an image doesn't count", "scan_data", "		s->count++;\n", ""),
    scan("the scan stays in front of the end of a block", "scan_data", "	s->pos++;\n	s->block = 0;", "	s->block = 0;"),
    scan("the descriptor of an image is one byte shorter", "scan_header", "i += 10; /* descriptor", "i += 9; /* descriptor"),
    scan("a descriptor may be cut", "scan_header", "if (n - i < 9)", "if (n - i < 8)"),
    scan("a file can't ask for endless plays", "scan_plays", "if (plays >= 0)", "if (plays > 0)"),
    scan("one frame more than there are", "add_frames", "while (d->index < d->scan.count)", "while (d->index <= d->scan.count)"),
    scan("the movie never begins", "add_frames", "if (!status && !d->begun)", "if (!status && d->begun)"),
    scan("planes and pixels are exchanged", "add_frames", "status = d->video ? send_planes", "status = !d->video ? send_planes"),
    scan("a careful attempt uses planes", "convert_gif", ".pixels = needs_pixels(img, config) }", ".pixels = 0 }", calls("add_frames")),
    // Files that are right, but too large for this reader
    scan("a file can't have an image", "scan_header", "!acceptable_frames(s->count + 1, s->sum.pixels, s->sum.results))", "1)", value),
    scan("an animation can have one frame less", "scan_header", "!acceptable_frames(s->count + 1,", "!acceptable_frames(s->count + 2,", value),
    scan("each screen is too large", "scan_gif", "	if (status)\n		return status;\n	s->pos = 13;", "	if (status || n > 13)\n		return 413;\n	s->pos = 13;", value),
    ["no picture can have more than 1,000,000 pixels", "codecs.c", "dimensions", "dimensions_limit(img, w, h, MOST_PIXELS)", "dimensions_limit(img, w, h, 1000000)", value],
    ["a result can't have so many pixels as it may", "codecs.c", "dimensions_limit", "MOST_LOSSLESS : MOST_RESULT)", "MOST_LOSSLESS : MOST_LOSSLESS)", value],
    scan("an animation ends after eight frames", "read_next", "	d->index += !status;", "	status = !status && d->index == 8 ? 413 : status;\n	d->index += !status;", value),
    scan("no movie begins", "begin_movie", "status = d->begun ? 0 : 413;", "status = 413;", value),
    scan("an animation ends after its first frame", "add_frames", "		if (!status && !d->begun)", "		if (!status && d->begun)\n			return 413;\n		if (!status && !d->begun)", value),
    scan("a still picture has no room", "still_frame", "!(img->scratch = malloc(4 * product(ROWS, w))))", "((img->scratch = malloc(4 * product(ROWS, w))), 1))", value),
    scan("no other writer can open a file", "gif_open", "if (!s->gif || gif_reserve(s->gif, scan.restores))", "if (!s->gif || !gif_reserve(s->gif, scan.restores))", value),
    scan("only the first frame is there for other writers", "gif_next", "index != s->index ? 500 :", "index != s->index ? 500 : index ? 413 :", value),
    scan("a file with one frame is too large", "convert_gif", "	if (!img->animated)\n		return still_frame(img);", "	if (!img->animated)\n		return 413;", value),
    scan("a file is too large for its first frame", "read_first_frame", "		status = still_frame(img);", "		status = 413;", value),
    ["a frame that restores the canvas is refused", "gif-reader.c", "draw_next_frame", "if (!g->saved_room && reserve_saved(g))", "if (!g->saved_room)", value],
    ["a canvas can't change to words", "gif-reader.c", "prepare_video", "		const int status = use_words(g);\n		if (status)\n			return status;", "		use_words(g);\n		return 413;", value],
    ["a canvas isn't there although it is", "gif-reader.c", "reserve_canvas", "	g->reserved = 1;\n	gif_says_empty();\n	return 0;", "	g->reserved = 1;\n	gif_says_empty();\n	return 413;", value],
];
