import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
r("/* The tables for less bits, one behind the other. Proof: z3; separate; cases WIDE_TABLE */\n", `/* The table for so many bits, behind those for less. Proof: z3; separate; cases WIDE_TABLE BITS_LESS_ONE:11 */
INLINE void
next_steps(uint32_t *tails, Most *most, const Codes *ac, int left, int wide)
PROMISE(
	SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)))
	needs(left >= 1 && left < WINDOW && IN_CASE(left))
	needs(!ALL_KNOWN(ac, wide) || EACH_LESS(LESS_IS, tails, most, left, wide))
	writes(NEW_ENTRIES(tails, TABLE), whole(most), seen_entry)
	gives(!ALL_KNOWN(ac, wide) || EACH_LESS(LESS_IS, tails, most, left + 1, wide))
)
{
	KNOW_WIDTH();
#ifdef BITS_LESS_ONE
	left = BITS_LESS_ONE + 1;
#endif
	code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);
}

/* The tables for less bits, one behind the other. Proof: z3; separate; cases WIDE_TABLE */
`);
r("		lessens(WINDOW - left)\n	)\n		code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);\n", "		lessens(WINDOW - left)\n	)\n		next_steps(tails, most, ac, left, wide);\n");
writeFileSync(f, t);
