// Mistakes in the order of the blocks of a JPEG scan, in its restart markers, and in which codes and tables they have, see ../planted.mjs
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
];
