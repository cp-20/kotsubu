import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
r("/* In promises: a word of the entry for any_window is the same as before. A narrow one has only one. */\n#define SAME_WORD(i) (out[ENTRIES(PLACE_OF_REST(any_window, WINDOW)) + (i) * wide] == before(out[ENTRIES(PLACE_OF_REST(any_window, WINDOW)) + (i) * wide]))\n", "/* In promises: the first entry for a code whose last bits are these */\n#define REST_FROM (((1 << bits) - 1 - code) << (WINDOW - bits))\n");
r("	gives(!IS_WINDOW(any_window) || any_window >> (WINDOW - bits) == code || (SAME_WORD(0) && SAME_WORD(1) && SAME_WORD(2) && SAME_WORD(3)))\n", "");
r("	SOME_ENTRIES(out, TABLE)\n	writes(NEW_ENTRIES(out, TABLE), seen_entry)\n	gives(!IS_WINDOW(any_window) || any_window >>", "	SOME_ENTRIES(out, TABLE)\n	writes(NEW_ENTRIES(out + ENTRIES(REST_FROM), 1 << (WINDOW - bits)), seen_entry)\n	gives(!IS_WINDOW(any_window) || any_window >>");
r("	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW) - (((1 << bits) - 1 - code) << (WINDOW - bits)));\n", "	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW) - REST_FROM);\n");
writeFileSync(f, t);
