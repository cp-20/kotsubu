// Mistakes that states-planted.mjs plants, one at a time: [what, mode, KIND of files or "", file, before, after]
export default [
    ["the levels for a gamma stay when the depth is another one", "again", "png", "png-reader.c", "shared_gamma == r->gamma && shared_largest == largest", "shared_gamma == r->gamma"],
    ["the tables of a scan stay for the next picture", "again", "jpeg", "jpeg-reader.c", "s->tables = ++numbers.last;", "s->tables = numbers.last = 1;"],
    ["colors behind the end of a small table are those of a frame before", "again", "gif", "gif-reader.c", "\tmemset(colors + count, 0, (COLORS - count) * 4);\n", ""],
    ["the canvas of an animation begins with old bytes", "filled", "gif", "gif-reader.c", "canvas = calloc(1, planned(room,", "canvas = malloc(planned(room,"],
    ["fax data can use codes that the table doesn't have", "filled", "tiff", "tiff-fax.c", "calloc(1, planned_constant(sizeof(FaxCodes), PLAN_FAX_CODES))", "malloc(planned_constant(sizeof(FaxCodes), PLAN_FAX_CODES))"],
    ["coefficients of the last picture stay where a scan has none", "filled", "jpeg", "jpeg-reader.c", "\t\t\tmemset(row_of(s, p) + p->row_bytes - n, 0, n);\n", "\t\t\t(void) n;\n"],
    ["a reader of JPEG files keeps the codes of its scans", "lanes", "jpeg", "jpeg-reader.c", "\tfree(r->kept_codes);\n", ""],
    ["there is no room behind the last pixels of an animation", "wrong", "gif", "gif-reader.h", "GIF_BEHIND = 32,", "GIF_BEHIND = 0,"],
    ["a scan may have levels behind the last one", "wrong", "jpeg", "jpeg-reader.c", "s->last < s->first || s->last > 63", "s->last < s->first"],
    ["the lanes count more markers than there is room for", "lanes", "", "jpeg-lanes.h", "\t\t\tif (lanes.marks >= lane_limits.marks)\n\t\t\t\tbreak;\n", ""],
    ["nobody asks whether there is memory for a scan", "refused", "jpeg", "jpeg-reader.c", "\tr->scan = calloc(1, planned_constant(sizeof(Scan), PLAN_JPEG_READER));\n", "\tr->scan = calloc(1, planned_constant(sizeof(Scan), PLAN_JPEG_READER));\n\tr->scan->first = 0;\n"],
];
