// Mistakes in the scan of a GIF file and in the loop over its frames: see ../planted.mjs. Most of them break several promises.
import { calls } from "./reasons.mjs";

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
];
