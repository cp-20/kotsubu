// Makes resize.c and resize.h of this version from the current ones.
import { readFileSync, writeFileSync } from "node:fs";
let c = readFileSync("try-resize/base/resize.c", "utf8"), h = readFileSync("try-resize/base/resize.h", "utf8");
const put = (s, a, b) => { if (s.split(a).length !== 2) throw new Error("not once: " + a.slice(0, 60)); return s.replace(a, () => b); };
h = put(h, "	int fed;                   /* source rows */", "	struct Strips *strips;\n	int fed;                   /* source rows */");
c = put(c, "/* ---- Pictures ---- */", readFileSync(import.meta.dirname + "/strips.inc", "utf8") + "\n/* ---- Pictures ---- */");
c = put(c, "/* The same for a large reduction, with blocks of the source */", readFileSync(import.meta.dirname + "/feed.inc", "utf8") + "\n/* The same for a large reduction, with blocks of the source */");
c = put(c, "	if (f->way == WAY_HALF)\n		half_rows", "	if (f->way == WAY_LANCZOS && f->strips)\n		strip_rows(f, rows, stride, n, out);\n	else if (f->way == WAY_HALF)\n		half_rows");
c = put(c, "	restart(f);\n	return f;", "	if (f->way == WAY_LANCZOS)\n		f->strips = strips_new(f);\n	restart(f);\n	return f;");
c = put(c, "	free(f->columns);\n", "	strips_free(f->strips);\n	free(f->columns);\n");
c = put(c, "	f->changed = (Rect) { 0 };\n	if (f->way", "	f->changed = (Rect) { 0 };\n	if (f->strips)\n		strips_restart(f);\n	if (f->way");
c = put(c, "f->line = malloc(4 * PADDED(out_w))", "f->line = malloc(4 * PADDED(out_w) + 64)");
writeFileSync(import.meta.dirname + "/resize.c", c); writeFileSync(import.meta.dirname + "/resize.h", h);
