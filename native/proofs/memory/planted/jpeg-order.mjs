// Mistakes in the order of the blocks of a JPEG scan, in its restart markers, and in which codes and tables they have, see ../planted.mjs
import { gives, keeps, value, writes } from "./reasons.mjs";

const reader = "jpeg-reader.c", block = "\t\t\tsequential_block(s, &blocks[k], &in, sums, x);\n";
const front = "\tmemcpy(sums, s->last_dc, sizeof(sums));\n\tCursor in = cursor_of(&s->bits);\n\tconst uint8_t *const floor = s->bits.bytes + s->bits.floor;\n\tBlocks blocks";
export default [
    ["the next bits are lost in front of each block", reader, "sequential_row", block, `\t\t\tin.bits = 0;\n${block}`],
    ["the blocks of an MCU come in the opposite order", reader, "sequential_row", block, block.replace("[k]", "[parts - 1 - k]")],
    ["means begin at 0 whenever more data comes", reader, "sequential_row", front, front.replace("memcpy(sums, s->last_dc, sizeof(sums))", "memset(sums, 0, sizeof(sums))")],
    ["a restart marker leaves the means", reader, "pass_marker", "\ts->fresh = 1;\n\tmemset(s->last_dc, 0, sizeof(s->last_dc));\n", "\ts->fresh = 1;\n"],
    ["restart markers come one MCU too early", reader, "pass_marker", "\ts->left = s->interval;\n\ts->ends = 0;\n", "\ts->left = s->interval > 1 ? s->interval - 1 : 1;\n\ts->ends = 0;\n"],
    ["the first byte behind a marker is lost", reader, "pass_marker", "\ts->pos++;\n\tbits_start(b);\n", "\ts->pos += s->pos + 1 < img->len ? 2 : 1;\n\tbits_start(b);\n"],
    ["a row ends where a marker was seen", reader, "read_scan_row", "\t\tif (s->x == s->across)\n\t\t\tbreak;\n\t\tif (s->x < stop) {", "\t\tif (s->x == s->across || b->over)\n\t\t\tbreak;\n\t\tif (s->x < stop) {"],
    ["the two numbers for the codes change places", reader, "add_blocks", ".dc = dc, .ac = AC + ac,", ".dc = ac, .ac = AC + dc,"],
    ["all components have the tables of the first one", reader, "add_blocks", ".slot = slot,", ".slot = 0,"],
    ["components share tables if only one of their codes is the same", reader, "add_components", "p[2 + 2 * slot] != p[2 + 2 * i]", "p[2 + 2 * slot] >> 4 != p[2 + 2 * i] >> 4"],
    ["codes that aren't there count as valid", reader, "add_component", "(s->last && r->codes[AC + ac].known != 1)", "(s->last && r->codes[AC + ac].known < 0)"],
    ["a table replaces the one of another slot", reader, "fill_part", "\tfill_tables(p->slot,", "\tfill_tables(p->slot & 1,"],
    ["a table is for the codes of the first part", reader, "fill_part", "&s->codes[p->ac], needed,", "&s->codes[s->part->ac], needed,"],
    ["a slot has only the tables of its first part", reader, "build_tables", "needed & ~done[p->slot],", "done[p->slot] ? 0 : needed,"],
    ["a scan begins with the bits of the one before", reader, "start_scan", "\ts->tables = ++numbers.last;\n\tbits_start(&s->bits);\n", "\ts->tables = ++numbers.last;\n"],
    ["a scan begins with a mean", reader, "add_component", "\ts->last_dc[k] = 0;\n", "\ts->last_dc[k] = s->number;\n"],
    ["a row goes on behind its end", reader, "sequential_row", "\t\t\tSAYS_BLOCK_ENDS(s);\n\t\t}\n\tkeep_cursor(&s->bits, &in);\n\tmemcpy(s->last_dc, sums, sizeof(sums));\n\ts->x = x;\n", "\t\t\tSAYS_BLOCK_ENDS(s);\n\t\t}\n\tkeep_cursor(&s->bits, &in);\n\tmemcpy(s->last_dc, sums, sizeof(sums));\n\ts->x = stop;\n"],
    ["a component has the mean of another one", reader, "sequential_block", "\tblock[0] = sums[b->component];\n\tSAYS_PLACE(b->to, b->scale);", "\tblock[0] = sums[b->component & 1];\n\tSAYS_PLACE(b->to, b->scale);"],
    ["the first restart marker comes at once", reader, "start_scan", "\ts->left = s->interval = r->interval;\n", "\ts->left = 0;\n\ts->interval = r->interval;\n"],
    ["a restart marker is needed behind the last MCU, too", reader, "read_scan_row", "\t\tif (s->x == s->across)\n\t\t\tbreak;\n\t\tif (s->x < stop) {\n", "\t\tif (s->x == s->across && (!s->interval || s->left))\n\t\t\tbreak;\n\t\tif (s->x < stop) {\n"],
    ["a file is refused when its last bytes come", reader, "read_scan_row", "\t\t\tif (b->at < b->floor) {\n", "\t\t\tif (b->at < b->floor || b->over) {\n"],
    ["nobody follows a baseline scan", reader, "read_mcus", "\tif (s->averages || progressive)\n\t\tSAYS_NO_WALK();", "\tif (s->averages || progressive || s->parts > 1)\n\t\tSAYS_NO_WALK();"],

    // The order of the blocks of each component, including padding
    ["a block repeats the horizontal position of its row", "jpeg-reader.c", "add_blocks", ".x = i % h, .y = i / h", ".x = i / h, .y = i / h", value],
    ["the rows in a component run backwards", "jpeg-reader.c", "add_blocks", ".x = i % h, .y = i / h", ".x = i % h, .y = v - 1 - i / h", value],
    ["the block count omits the current block", "jpeg-reader.c", "add_blocks", ".blocks = h * v - i,", ".blocks = h * v - 1 - i,", value],
    ["the second block switches predictors", "jpeg-reader.c", "add_blocks", "(Part) { .component = k, .scale = c->scale", "(Part) { .component = i ? (k + 1) & 3 : k, .scale = c->scale", value],
    ["the stride is cut to the number of blocks in an MCU", "jpeg-reader.c", "add_blocks", ".stride = c->stride, .row_bytes = c->row_bytes", ".stride = h, .row_bytes = c->row_bytes", value],
    ["every row of a noninterleaved scan uses the sampling width", "jpeg-reader.c", "add_component", "const int h = alone ? 1 : c->h, v = alone ? 1 : c->v", "const int h = c->h, v = alone ? 1 : c->v", gives],
    ["a component has the previous one's sampling height", "jpeg-reader.c", "add_component", "v = alone ? 1 : c->v, first = s->parts", "v = alone ? 1 : r->component[k ? k - 1 : k].v, first = s->parts", gives],
    ["the order program leaves one block behind", "proofs/memory/scan-tables.h", "says_part_order", "order->first[i + 1] = end;", "order->first[i + 1] = end ? end - 1 : 0;", gives],
    ["a new component reuses the preceding rectangle", "jpeg-reader.c", "add_components", "says_part_order(order, i, s->part[before_part].component, s->parts)", "says_part_order(order, i, s->part[before_part].component, before_part)", keeps],
    ["the first component always has exactly one block", "jpeg-reader.c", "add_components", "slot, count == 1);", "slot, !i || count == 1);", keeps],
    ["a scan goes back to the previous table number", "jpeg-reader.c", "start_scan", "s->tables = ++numbers.last;", "s->tables = numbers.last;", gives],
    ["the scan is one restart interval too long", "jpeg-reader.c", "start_scan", "s->left = s->interval = r->interval;", "s->left = s->interval = r->interval != 2 ? r->interval : 3;", gives],
    ["a gray scan uses the width of the frame", "jpeg-reader.c", "start_scan", "s->across = count > 1 ? r->across : c->across;", "s->across = r->across;", gives],
    ["a scan uses the other component's codes after start", "jpeg-reader.c", "start_scan", "const int others = s->part->blocks;", "s->part[0].dc ^= 1;\n\tconst int others = s->part->blocks;", "every block keeps its place and codes from SOS"],

    // The entry to the sequential reader, the samples and its final marker
    ["a valid scan with two blocks is refused before it starts", "jpeg-reader.c", "scan_fits", "if (!(SCAN_FITS(s) & SCAN_POSITION(s)) || !BITS(&s->bits))", "if (s->parts == 2 || !(SCAN_FITS(s) & SCAN_POSITION(s)) || !BITS(&s->bits))", gives],
    ["the stream starts in the second entropy segment", "proofs/memory/jpeg-scan.h", "says_scan", "said_scan.marks = 0;", "said_scan.marks = 1;", gives],
    ["the walk begins in an error state", "proofs/memory/jpeg-walk.h", "says_scan", "said_walk.status = WALK_GOING;", "said_walk.status = WALK_WRONG;", gives],
    ["one complete row is enough for an entire picture", "jpeg-reader.c", "picture_rows", "while (s->y < s->down)\n\tLOOP(", "while (s->y < s->down && !s->y)\n\tLOOP(", /scan_ends\(\) is called|this gives\(\)/],
    ["the picture stops before the marker", "jpeg-reader.c", "picture_rows", "return scan_ends(s, img);", "return 0;", gives],
    ["a sequential scan loses its witness at entry", "jpeg-reader.c", "read_picture", "SAYS_SCAN(s, img, r->progressive);", "SAYS_SCAN(s, img, r->progressive);\n\tSAYS_LOST(s);", gives],
    ["a fresh table is mistaken for an unavailable one", "jpeg-reader.c", "read_picture", "if (!scan_goes_on(r, s, img, s->down))", "if (numbers.shared != s->tables || !scan_goes_on(r, s, img, s->down))", gives],
    ["a complete picture leaves the marker on the wrong byte", "jpeg-reader.c", "read_picture", "return picture_rows(r, s, img);", "const int result = picture_rows(r, s, img);\n\tif (!result && s->pos) s->pos--;\n\treturn result;", gives],

    // The space for the levels of each MCU
    ["two blocks in a component begin at the same column", "jpeg-reader.c", "blocks_in", ".at = p->row + (p->x << (2 * p->scale + 1)),", ".at = p->row,", gives],
    ["the distance to the next MCU is always one block", "jpeg-reader.c", "blocks_in", ".shift = 2 * p->scale + p->step,", ".shift = 2 * p->scale + 1,", gives],
    ["a coefficient overwrites the preceding MCU", "jpeg-reader.c", "sequential_block", "\tblock[0] = sums[b->component];\n", "\tblock[0] = sums[b->component];\n\tif (x) s->coefficients[b->at] ^= 1;\n", writes],
    ["the stored mean is lost before the next block", "jpeg-reader.c", "sequential_row", "\t\t\tsequential_block(s, &blocks[k], &in, sums, x);\n", "\t\t\tsequential_block(s, &blocks[k], &in, sums, x);\n\t\t\tscan_block(s, &blocks[k], x)[0] ^= 1;\n", "the mean is in the block of this part"],
    ["a level of the block is lost before the next part", "jpeg-reader.c", "sequential_row", "\t\t\tsequential_block(s, &blocks[k], &in, sums, x);\n", "\t\t\tsequential_block(s, &blocks[k], &in, sums, x);\n\t\t\tif (blocks[k].scale) scan_block(s, &blocks[k], x)[1] ^= 1;\n", "the level is in the block of this part"],
    ["all the blocks of a component use its first row", "jpeg-reader.c", "start_row", "p->row_bytes, above + p->y);", "p->row_bytes, above);", value],
    ["the last byte of a row keeps the old level", "jpeg-reader.c", "start_row", "memset(row_of(s, p) + p->row_bytes - n, 0, n);", "memset(row_of(s, p) + p->row_bytes - n, 0, n - 1);", value],
    ["an even scan number prevents the clear", "jpeg-reader.c", "add_bits_known", "c->seen = s->number;", "c->seen = s->number | 1;", gives],
    ["a partial group takes no space", "jpeg-reader.c", "divide_up", "return (a + b - 1) / b;", "return a / b;", gives],
    ["the last visible block is missing in the column", "jpeg-reader.c", "choose_size", "c->down = divide_up(r->h * v, down);", "c->down = divide_up(r->h * v - 1, down);", gives],
    ["the rows are packed without rounding to eight blocks", "jpeg-reader.c", "choose_size", "c->stride = (r->across * h + 7) & ~7;", "c->stride = r->across * h;", gives],
    ["a sequential scan keeps two MCU rows", "jpeg-reader.c", "choose_band", "r->band = r->buffered ? r->down : least;", "r->band = r->buffered ? r->down : 2;", gives],
    ["all components begin at the first byte of the buffer", "jpeg-reader.c", "allocate_rows", "c->begin = room;", "c->begin = 0;", value],
    ["only one row of a tall component is allocated", "jpeg-reader.c", "allocate_rows", "room += (size_t) r->band * c->v * c->row_bytes;", "room += (size_t) r->band * c->row_bytes;", value],

    ["the scan width is rounded up in units of one pixel", "jpeg-reader.c", "start_picture", "r->across = divide_up(r->w, unit * r->most_h);", "r->across = divide_up(r->w, r->most_h);", gives],
    ["the last scan row uses the preceding height", "jpeg-reader.c", "start_picture", "r->down = divide_up(r->h, unit * r->most_v);", "r->down = divide_up(r->h - 1, unit * r->most_v);", gives],
];
