import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
const a = t.indexOf("/* In promises: the same as above, for a code of a first coefficient */"), b = t.indexOf("/* The entries for the start of a block, if it has a code"); if (a < 0 || b < a) throw 1;
t = t.slice(0, a) + `/* In promises: the same as above, for a code of a first coefficient */
#define FIRST_KNOWN (IS_WINDOW(any_window) && NOTHING_LEFT && any_first_code == n && any_first_size == size && BEHIND_IS(tails, most, FIRST_LEFT(size, n), wide))

` + t.slice(b);
r("	gives(!FIRST_KNOWN || FIRST_ENTRY(out, PLACE_OF_REST(any_window, WINDOW - n)))\n", "	gives(!FIRST_KNOWN || START_IS(out, PLACE_OF_REST(any_window, WINDOW - n), wide))\n");
r("			keeps(!FIRST_KNOWN || PLACE_OF_REST(any_window, left) >> tail >= j || FIRST_ENTRY(out, PLACE_OF_REST(any_window, left)))\n", "			keeps(!any || PLACE_OF_REST(any_window, left) >> tail >= j || START_IS(out, PLACE_OF_REST(any_window, left), wide))\n");
r("	const int left = WINDOW - n, used = n + size, tail = left - size;\n	SEE", "	const int left = WINDOW - n, used = n + size, tail = left - size;\n	known(int, any, FIRST_KNOWN);\n	SEE");
writeFileSync(f, t);
open("native/proofs/memory/lane-tables.h");
r("#define LATER_IS(t, wide) COPY_IS(t, PLACE_OF_REST(any_window, WINDOW), 0, 0, LATER_STEP(wide), any_step[WINDOW - LATER], any_shown[WINDOW - LATER], wide)", "#define LATER_IS(t, wide) ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), BOTH_STEPS(LATER_STEP(wide), any_step[WINDOW - LATER]), any_shown[WINDOW - LATER], wide)");
writeFileSync(f, t);
