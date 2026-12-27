// Mistakes in the file of an animation: see ../planted.mjs
import { calls, keeps, value } from "./reasons.mjs";

export default [
    ["a frame that changes nothing is missing", "webp.c", "add_picture", "	const int changed = !rect_empty(r);\n", "	const int changed = !rect_empty(r);\n	if (!changed && m->frames)\n		return 0;\n", value],
    ["a frame that changes nothing has no time", "webp.c", "add_picture", "unchanged(duration);\n	const int", "unchanged(rect_empty(r) ? 0 : duration);\n	const int", calls("add_picked_lossless")],
    ["an animation that plays 65,536 times never ends", "webp.c", "finish_webp", "put16(m->head + HEADER - 2, loops < 65535 ? loops : 65535);", "put16(m->head + HEADER - 2, loops);", value],
    ["the color profile doesn't count", "webp.c", "start_frame", "if ((uint64_t) m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE) {", "if ((uint64_t) m->out.size + FRAME_HEAD + size > MOST_MOVIE) {", value],
    ["an animation of 11 MiB is too large", "webp.c", "start_frame", "if ((uint64_t) m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE) {", "if ((uint64_t) m->out.size + FRAME_HEAD + size + m->profile > MOST_MOVIE - (1 << 20)) {", value],
    ["the file says that it is eight bytes longer", "webp.c", "finish_webp", "put32(m->head + 4, m->out.size - 8);", "put32(m->head + 4, m->out.size);", value],
    ["there is a zero behind the end of the file", "webp.c", "finish_webp", "		*out = m->out;\n		m->out = (Output) { 0 };\n		m->head = NULL;", "		output_write(&m->out, \"\", 1);\n		*out = m->out;\n		m->out = (Output) { 0 };\n		m->head = NULL;", value],
    ["the first frame gets a smaller place, and nobody says that there is alpha around it", "webp.c", "start_frame", "ALPHA_FLAG;\n	put_frame(", "0;\n	put_frame(", value],
    ["only the first frame can say that there is alpha", "webp.c", "repeat_frame", "	if (p->alpha)\n		m->head[20]", "	if (p->alpha && !index)\n		m->head[20]", value],
    ["the frames of a queue are written backwards", "webp.c", "flush", "const Queued q = queued(m, i);", "const Queued q = queued(m, count - 1 - i);", keeps],
    ["a large picture has the number of the frame before", "webp.c", "write_alone", "flush(m, m->frames);", "flush(m, m->frames - m->waiting);", calls("flush")],
    ["a color profile takes the flag for alpha away", "webp.c", "add_rgb_profile", "\t\tflags |= old[20];\n", "\t\tflags |= old[20] & ~ALPHA_FLAG;\n", value],
    ["a color profile leaves the size of the old file", "webp.c", "add_rgb_profile", "put_file(p, file->size);", "put_file(p, file->size - chunk_size(profile->size));", value],
];
