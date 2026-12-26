import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-lanes.h");
r("/* Make the table for single codes. */", "/* In promises: what it has for any_next */\n#define SINGLE_SAYS(symbol, n) (!SIZE_OF(symbol) && RUN_OF(symbol) < 15 ? 0 : RUN_OF(symbol) << AT_RUN | SIZE_OF(symbol) << AT_SIZE | (n))\n#define SINGLE_RIGHT(t, c) (!ANY_CODE(c) || (t)[any_next >> (16 - SINGLE_BITS)] == (any_length <= SINGLE_BITS ? SINGLE_SAYS(ANY_SYMBOL(c), any_length) : 0))\n\n/* Make the table for single codes. Proof: z3 */");
r("	writes(bytes(t, sizeof(*t) << SINGLE_BITS))\n)\n{\n	memset", "	writes(bytes(t, sizeof(*t) << SINGLE_BITS))\n	gives(SINGLE_RIGHT(t, c))\n)\n{\n	known(int, ready, CODES_READY(c));\n	known(int, right, ready && HAS_LENGTH(c, any_next, any_length) ? any_length <= SINGLE_BITS ? SINGLE_SAYS(ANY_SYMBOL(c), any_length) : 0 : -1);\n	known(int, place, (uint16_t) any_next >> (16 - SINGLE_BITS));\n	memset");
r("	for (int n = 1; n <= SINGLE_BITS; n++)\n	CODES_LOOP(n, k, at, SINGLE_BITS, bytes(t, sizeof(*t) << SINGLE_BITS))\n", `	for (int n = 1; n <= SINGLE_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) << SINGLE_BITS))
		keeps(n >= 1 && n <= SINGLE_BITS + 1 && at >= 0 && at <= 1 << SINGLE_BITS)
		keeps(LENGTH_NEXT(c, n, k, (1 << SINGLE_BITS) - at, SINGLE_BITS))
		keeps(right < 0 || t[place] == (place < (1 << SINGLE_BITS) - at ? right : 0))
		lessens(SINGLE_BITS + 1 - n)
	)
`);
r("		CODES_LOOP_INSIDE(i, k, at, c->counts[n], SINGLE_BITS, bytes(t, sizeof(*t) << SINGLE_BITS))\n", `		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) << SINGLE_BITS))
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << SINGLE_BITS)
			keeps(COMES_NEXT(c, n, i, k, (1 << SINGLE_BITS) - at, SINGLE_BITS))
			keeps(right < 0 || t[place] == (place < (1 << SINGLE_BITS) - at ? right : 0))
			lessens(c->counts[n] - i)
		)
`);
r("			COUNTS(j, all, bytes(t, sizeof(*t) << SINGLE_BITS))\n", `			LOOP(
				writes(j, bytes(t, sizeof(*t) << SINGLE_BITS))
				keeps(j >= 0 && j <= all)
				keeps(right < 0 || t[place] == (place < from + j ? right : 0))
				lessens(all - j)
			)
`);
writeFileSync(f, t);
