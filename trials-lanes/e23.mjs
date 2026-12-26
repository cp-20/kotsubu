import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
r("!ALL_KNOWN(ac, wide) || EACH_LESS(LESS_IS, tails, most, WINDOW, wide)", "!ALL_KNOWN(ac, wide) || TAILS_RIGHT(tails, most, wide)");
{ const a = t.indexOf("/* Proof: z3; separate; cases WIDE_TABLE */\nINLINE void\nrest_steps("), b = t.indexOf("/* The table for so many bits, behind those for less.");
t = t.slice(0, a) + `/* The entries for the i-th code with n bits, if a step can lead to them. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
one_rest(uint32_t *out, const Codes *ac, int n, int i, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE)
	needs(object(ac, sizeof(*ac)) && n > WINDOW && n <= 16 && i >= 0 && i < ac->counts[n])
	needs(!RESTS_KNOWN(ac) || REST_RIGHT(out, RESTS_BEFORE(ac, n, i) ? any_rest_code : 0, wide))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!RESTS_KNOWN(ac) || REST_RIGHT(out, RESTS_BEFORE(ac, n, i + 1) ? any_rest_code : 0, wide))
)
{
	KNOW_WIDTH();
	const int bits = n - ones_of(ac), code = (ac->limit[n - 1] >> (16 - n)) + i;
	if (bits >= 1 && bits <= WINDOW)
		rest_entries(out, bits, code & ((1 << bits) - 1), ac->symbols[(uint8_t) (ac->offset[n] + code)], wide);
}

/* Proof: z3; separate; cases WIDE_TABLE */
INLINE void
rest_steps(uint32_t *out, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE)
	needs(object(ac, sizeof(*ac)))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!RESTS_KNOWN(ac) || REST_RIGHT(out, any_rest_code, wide))
)
{
	KNOW_WIDTH();
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW));
	fill_steps(out, TABLE, 0, UNKNOWN, wide);
	for (int n = WINDOW + 1; n <= 16; n++)
	LOOP(
		writes(n, NEW_ENTRIES(out, TABLE), seen_entry)
		keeps(n > WINDOW && n <= 17)
		keeps(!RESTS_KNOWN(ac) || REST_RIGHT(out, any_rest_code < n ? any_rest_code : 0, wide))
		lessens(17 - n)
	)
		for (int i = 0; i < ac->counts[n]; i++)
		LOOP(
			writes(i, NEW_ENTRIES(out, TABLE), seen_entry)
			keeps(i >= 0 && i <= ac->counts[n])
			keeps(!RESTS_KNOWN(ac) || REST_RIGHT(out, RESTS_BEFORE(ac, n, i) ? any_rest_code : 0, wide))
			lessens(ac->counts[n] - i)
		)
			one_rest(out, ac, n, i, wide);
}

` + t.slice(b); }
r(`/* The entries for the start of a block, if it has`, `/* The entries for the start of a block, if it has`);
r(`/* One of 1 << LATER groups`, `/* The table for a whole window. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
whole_steps(uint32_t *out, const uint32_t *tails, Most *most, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)))
	writes(NEW_ENTRIES(out, TABLE), most[WINDOW], seen_entry)
	gives(!ALL_KNOWN(ac, wide) || !TAILS_RIGHT(tails, most, wide) || ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), any_step[WINDOW], any_shown[WINDOW], wide))
)
{
	KNOW_WIDTH();
	code_steps(out, tails, most, ac, WINDOW, wide);
}

/* One of 1 << LATER groups`);
r("	code_steps(t + ENTRIES(TABLE), tails, most, ac, WINDOW, wide);", "	whole_steps(t + ENTRIES(TABLE), tails, most, ac, wide);");
{ const a = t.indexOf("	for (int kind = 0; kind < 4; kind++)\n	LOOP("), b = t.indexOf("/* In promises: the codes, and room for the tables of all kinds */");
t = t.slice(0, a) + `	/* Nothing begins with only ones. */
	fill_steps(t, 1, 0, 0, wide);
	fill_steps(t + ENTRIES(TABLE), 1, 0, 0, wide);
	fill_steps(rest, 1, 0, 0, wide);
	fill_steps(later, 1, 0, 0, wide);
}

` + t.slice(b); }
r("/* Proof: z3; separate */\nSTEP void\nnarrow_steps", "/* Proof: any-tables; z3; separate */\nSTEP void\nnarrow_steps");
r("/* Proof: z3; separate */\nSTEP void\nwide_steps", "/* Proof: any-tables; z3; separate */\nSTEP void\nwide_steps");
writeFileSync(f, t);
open("native/proofs/memory/lane-tables.h");
r(`#define STARTS_KNOWN(c, t, most, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && FIRST_CODE_IS(c) && BEHIND_IS(t, most, ANY_FIRST_LEFT, wide))
`, `#define TAILS_RIGHT(t, most, wide) (IS_WINDOW(any_window) && NOTHING_LEFT && EACH_LESS(LESS_IS, t, most, WINDOW, wide))
#define STARTS_KNOWN(c, t, most, wide) (CHANGE_KNOWN(c) && TAILS_RIGHT(t, most, wide))
`);
r("#define LATER_KNOWN(t, most, wide) (IS_WINDOW(any_window) && BEHIND_IS(t, most, WINDOW - LATER, wide))", "#define LATER_KNOWN TAILS_RIGHT");
r("!ALL_KNOWN(ac, wide) || !CODES_READY(dc) || !FIRST_CODE_IS(dc) ||", "!ALL_KNOWN(ac, wide) || !CHANGE_KNOWN(dc) ||");
r(`/* The entry has a code with so many bits, or none. */`, `/* It has fewer bits, or it's one of the first i codes with n bits. */
#define RESTS_BEFORE(c, n, i) (any_rest_code < (n) || (any_rest_code == (n) && REST_NUMBER(c, n) < (i)))
/* The entry has a code with so many bits, or none. */`);
r(`_Bool __CPROVER_uninterpreted_all_known(const Codes *c, int wide);
#undef ALL_KNOWN
#define ALL_KNOWN __CPROVER_uninterpreted_all_known
#endif`, `_Bool __CPROVER_uninterpreted_all_known(const Codes *c, int wide);
_Bool __CPROVER_uninterpreted_change_known(const Codes *c);
_Bool __CPROVER_uninterpreted_rests_known(const Codes *c);
#undef ALL_KNOWN
#define ALL_KNOWN __CPROVER_uninterpreted_all_known
#define CHANGE_KNOWN __CPROVER_uninterpreted_change_known
#define RESTS_KNOWN __CPROVER_uninterpreted_rests_known
#endif`);
t = t.replace("#define CHANGE_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && FIRST_CODE_IS(c))\n", "#ifndef ANY_TABLES\n#define CHANGE_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && FIRST_CODE_IS(c))\n#endif\n");
t = t.replace(/(#define RESTS_KNOWN\(c\) .*\n)/, "#ifndef ANY_TABLES\n$1#endif\n");
writeFileSync(f, t);
