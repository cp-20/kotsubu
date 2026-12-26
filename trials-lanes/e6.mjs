import { readFileSync, writeFileSync } from "node:fs";
let f = "native/proofs/memory/lane-tables.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r("/* The place of an entry for the lowest r bits: tables have the bits inverted. */", `/* ---- The start of a block, and the rest of a code or value ---- */

/* A code for first coefficients with n bits and this size at the start of a window. Its change goes to the sum, and
 * the codes behind it can follow: \`more\` and \`shown\` are for the bits that are left. */
#define FIRST_CHANGE(change, wide) ((wide) ? (uint64_t) ((uint32_t) -(change) << WIDE_SUM) : 0)
#define UNKNOWN_STEP(wide) NEW_STEP(63, 0, 0, 0, wide)
#define FIRST_FAR(size, n) ((n) + (size) > WINDOW)
#define FIRST_LEFT(size, n) (FIRST_FAR(size, n) ? 0 : WINDOW - (n) - (size))
#define FIRST_STEP(window, size, n, wide) (FIRST_FAR(size, n) ? BOTH_STEPS(FIRST_CHANGE(LONG_CHANGE, wide), \\
	(n) + (size) <= MOST_SHIFT ? NEW_STEP((n) + (size), (n) + (size), 1, KIND, wide) : NEW_STEP(63, (n) + (size) - LATER, 1, 3 * KIND, wide)) : \\
	BOTH_STEPS(FIRST_CHANGE(EXTENDED(VALUE_BITS(window, size, n, WINDOW), size), wide), NEW_STEP((n) + (size), (n) + (size), 1, KIND, wide)))
#define FIRST_SAYS(window, size, n, more, shown, wide) ((size) > MOST_DC ? UNKNOWN_STEP(wide) : \\
	FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? FIRST_STEP(window, size, n, wide) : BOTH_STEPS(FIRST_STEP(window, size, n, wide), more))
#define FIRST_SHOWN(size, n, more, shown, wide) ((size) > MOST_DC || FIRST_FAR(size, n) || NOT_BOTH(1, more, shown, wide) ? 0 : SHOWN_BEHIND(shown, 1))

/* The rest of a long code, which has so many bits */
#define REST_SAYS(symbol, bits, wide) ( \\
	ENDS(symbol) ? NEW_STEP(63, bits, 0, NEXT_BLOCK - 2 * KIND, wide) : \\
	(wide) && SIZE_OF(symbol) ? NEW_STEP(63, (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND - PLAIN, wide) : \\
	(bits) + SIZE_OF(symbol) <= MOST_SHIFT ? NEW_STEP((bits) + SIZE_OF(symbol), (bits) + SIZE_OF(symbol), RUN_OF(symbol) + 1, -KIND, wide) : \\
	NEW_STEP(63, (bits) + SIZE_OF(symbol) - LATER, RUN_OF(symbol) + 1, KIND, wide))
#define REST_SHOWN(symbol) ((uint64_t) SIZE_OF(symbol) << (RUN_OF(symbol) < SHOWN ? SHOWN_AT(RUN_OF(symbol)) : 0))
/* 16 bits, if so many ones are in front of a window */
#define BEHIND_ONES(window, ones) ((((1 << (ones)) - 1) << (16 - (ones))) | ((window) >> ((ones) - (16 - WINDOW))))

/* The last bits of a value, with the codes behind them */
#define LATER_STEP(wide) NEW_STEP(LATER, LATER, 0, -2 * KIND, wide)

/* The place of an entry for the lowest r bits: tables have the bits inverted. */`);
writeFileSync(f, t);
f = "trials-lanes/compare.c"; t = readFileSync(f, "utf8");
r("			code_steps(out, t, most, p, WINDOW, wide);\n", "			code_steps(out, t, most, p, WINDOW, wide);\n			Codes d; do codes(&d); while (!CODES_READY(&d)); for (int i = 0; i < 256; i++) d.symbols[i] = some(9) ? some(12) : some(40); const Codes *q = &d;\n			static uint32_t zero[4 * TABLE], rest[4 * TABLE], later[4 * TABLE]; first_steps(zero, t, most, q, wide); rest_steps(rest, p, wide);\n			for (int j = 0; j < 256; j++) copy_steps(later + ENTRIES(j * 16), t + ENTRIES(16), 16, most[4], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);\n");
r("for (int r = 1; r <= WINDOW; r++) {", "{ for (int r = 1; r <= WINDOW; r++) {"); r("bad++ < 10) printf(\"most: wide %d r %d\\n\", wide, r); }\n			}\n", `bad++ < 10) printf("most: wide %d r %d\\n", wide, r); }
			}
			const int at = PLACE_OF_REST(any_window, WINDOW), ones = ONES_OF(p);
			int n = 0, s = 0; for (int l = 1; l <= WINDOW; l++) if (HAS_LENGTH(q, any_window << 4, l)) { n = l; s = SYMBOL_OF(q, any_window << 4, l); }
			const int b = n ? FIRST_LEFT(s, n) : 0; const uint64_t more = any_step[b], sh = any_shown[b];
			if (!ENTRY_IS(zero, at, n ? FIRST_SAYS(any_window, s, n, more, sh, wide) : UNKNOWN_STEP(wide), n ? FIRST_SHOWN(s, n, more, sh, wide) : 0, wide) && bad++ < 10) printf("first: wide %d window %x n %d size %d left %d: %llx not %llx\\n", wide, any_window, n, s, b, (long long) STEP_IN(zero, at, wide), (long long) (n ? FIRST_SAYS(any_window, s, n, more, sh, wide) : 0));
			if (!COPY_IS(later, at, 0, 0, LATER_STEP(wide), any_step[4], any_shown[4], wide) && bad++ < 10) printf("later: wide %d\\n", wide);
			if (ones >= 4 && ones < 12) { n = 0; const int next = BEHIND_ONES(any_window, ones); for (int l = WINDOW + 1; l <= 16; l++) if (HAS_LENGTH(p, next, l)) { n = l; s = SYMBOL_OF(p, next, l); }
				rests += !!n; if (!ENTRY_IS(rest, at, n ? REST_SAYS(s, n - ones, wide) : UNKNOWN_STEP(wide), n ? REST_SHOWN(s) : 0, wide) && bad++ < 10) printf("rest: wide %d window %x n %d symbol %x ones %d: %llx\\n", wide, any_window, n, s, ones, (long long) STEP_IN(rest, at, wide)); }
			}
`);
r("longer = 0;", "longer = 0, rests = 0;"); r("PASSED_BY(any_step[r], wide) > most[r].passed", "r < WINDOW && (PASSED_BY(any_step[r], wide) > most[r].passed"); r("any_shown[r] << 8 * most[r].reach) )", "any_shown[r] << 8 * most[r].reach)))");
r('#include "../native/proofs/memory/lane-tables.h"\n', ""); r('static int any_window, any_code[13], any_symbol[13];\nstatic uint64_t any_step[13], any_shown[13];\n', 'static int any_window, any_code[13], any_symbol[13];\nstatic uint64_t any_step[13], any_shown[13];\n#include "../native/proofs/memory/lane-tables.h"\n');
r('%ld wrong\\n", ready, seen, longer, bad', '%ld of rests, %ld wrong\\n", ready, seen, longer, rests, bad'); writeFileSync(f, t);
