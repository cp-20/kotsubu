import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/proofs/memory/lane-tables.h");
r("#define ANY_STEP_IS(r, c, wide) (CODE_IS(r, c, any_window, any_code, any_symbol) && \\\n	any_step[r] == (any_code[r] ? STEP_SAYS(any_symbol[r], any_code[r], r, any_step[ANY_BEHIND(r, wide)], any_shown[ANY_BEHIND(r, wide)], wide) : NO_STEP(c, r, wide)) && \\\n	any_shown[r] == ((wide) && any_code[r] ? SHOWN_SAYS(any_window, any_symbol[r], any_code[r], r, any_step[ANY_BEHIND(r, wide)], any_shown[ANY_BEHIND(r, wide)], wide) : 0))",
`/* This code with n bits is the first one in the lowest r bits, and the numbers for r bits are what it says. */
#define STEP_MEANS(r, symbol, n, wide) (any_step[r] == STEP_SAYS(symbol, n, r, any_step[BEHIND(symbol, n, r, wide)], any_shown[BEHIND(symbol, n, r, wide)], wide) && \\
	any_shown[r] == ((wide) ? SHOWN_SAYS(any_window, symbol, n, r, any_step[BEHIND(symbol, n, r, wide)], any_shown[BEHIND(symbol, n, r, wide)], wide) : 0))
#define ANY_STEP_IS(r, c, wide) (CODE_IS(r, c, any_window, any_code, any_symbol) && \\
	(any_code[r] ? STEP_MEANS(r, any_symbol[r], any_code[r], wide) : any_step[r] == NO_STEP(c, r, wide) && any_shown[r] == 0))`);
writeFileSync(f, t);
open("native/jpeg-steps.h");
const a = t.indexOf("/* In promises: the entry for what follows this code in any_window"), b = t.indexOf("/* The entries for a code with n bits and this symbol"); 
t = t.slice(0, a) + `/* In promises: any_window has this code, and everything is known about it. Then the entry and the Most are right. */
#define CODE_KNOWN (IS_WINDOW(any_window) && NOTHING_LEFT && STEP_MEANS(left, symbol, n, wide) && BEHIND_IS(tails, most, BEHIND(symbol, n, left, wide), wide))
#define CODE_ENTRY ENTRY_IS(out, PLACE_OF_REST(any_window, left - n), any_step[left], any_shown[left], wide)

` + t.slice(b);
r("	gives(!CODE_KNOWN || CODE_MEANS(CODE_ENTRY))\n	gives(!CODE_KNOWN || left == WINDOW || CODE_MEANS(CODE_MOST))\n", "	gives(!CODE_KNOWN || CODE_ENTRY)\n	gives(!CODE_KNOWN || left == WINDOW || MOST_ABOVE(returned, any_step[left], any_shown[left], wide))\n");
r("		keeps(!CODE_KNOWN || PLACE_OF_REST(any_window, rest) >> tail >= j || CODE_MEANS(CODE_ENTRY))\n", "		keeps(!any || PLACE_OF_REST(any_window, rest) >> tail >= j || CODE_ENTRY)\n");
r("	const uint64_t e = new_step(used, used, passed, 0, wide);\n	SEE_ENTRY", "	const uint64_t e = new_step(used, used, passed, 0, wide);\n	known(int, any, CODE_KNOWN);\n	SEE_ENTRY");
r(" * Proof: z3; cases WIDE_TABLE */\nINLINE Most", " * Proof: z3; separate; cases WIDE_TABLE */\nINLINE Most"); r("go on behind the window. Proof: z3; cases WIDE_TABLE */", "go on behind the window. Proof: z3; separate; cases WIDE_TABLE */");
writeFileSync(f, t);
