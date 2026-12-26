import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/proofs/memory/lane-tables.h");
r("#ifdef CBMC\n/* Like says_lane_code(), for a first coefficient. Proof: z3 */", `/* What the four tables have for any_window, one behind the other: for the start of a block, for its other codes, for the rest of
 * a long one, and for the last bits of a value. A window of only ones has nothing in all of them. */
#define KIND_AT(kind) ((kind) * TABLE + PLACE_OF_REST(any_window, WINDOW))
#define ONLY_ONES (PLACE_OF_REST(any_window, WINDOW) == 0)
#define KIND_IS(t, kind, step, shown, wide) ENTRY_IS(t, KIND_AT(kind), ONLY_ONES ? 0 : (step), ONLY_ONES ? 0 : (shown), wide)
#define STARTS_RIGHT(t, dc, ac, wide) (!ALL_KNOWN(ac, wide) || !CODES_READY(dc) || !FIRST_CODE_IS(dc) || KIND_IS(t, 0, START_STEP(wide), START_SHOWN(wide), wide))
#define OTHERS_RIGHT(t, ac, wide) (!ALL_KNOWN(ac, wide) || KIND_IS(t, 1, any_step[WINDOW], any_shown[WINDOW], wide))
#define RESTS_RIGHT(t, ac, wide) (!RESTS_KNOWN(ac) || KIND_IS(t, 2, any_rest_code ? REST_SAYS(any_rest_symbol, any_rest_code - ONES_OF(ac), wide) : UNKNOWN_STEP(wide), \\
	any_rest_code ? REST_SHOWN(any_rest_symbol) : 0, wide))
#define LATERS_RIGHT(t, ac, wide) (!ALL_KNOWN(ac, wide) || KIND_IS(t, 3, BOTH_STEPS(LATER_STEP(wide), any_step[WINDOW - LATER]), any_shown[WINDOW - LATER], wide))
/* For all four, in gives() or keeps() */
#define TABLES_RIGHT(clause, t, dc, ac, wide) clause(STARTS_RIGHT(t, dc, ac, wide)) clause(OTHERS_RIGHT(t, ac, wide)) clause(RESTS_RIGHT(t, ac, wide)) clause(LATERS_RIGHT(t, ac, wide))

#ifdef CBMC
/* Like says_lane_code(), for a first coefficient. Proof: z3 */`);
writeFileSync(f, t);
open("native/jpeg-steps.h");
r("	for (int kind = 0; kind < 4; kind++)\n	COUNTS(kind, 4, NEW_ENTRIES(t, 4 * TABLE))\n", `	SEE_ENTRY(0);
	for (int kind = 0; kind < 4; kind++)
	LOOP(
		writes(kind, NEW_ENTRIES(t, 1), NEW_ENTRIES(t + ENTRIES(TABLE), 1), NEW_ENTRIES(t + ENTRIES(2 * TABLE), 1), NEW_ENTRIES(t + ENTRIES(3 * TABLE), 1))
		keeps(kind >= 0 && kind <= 4)
		keeps(kind <= 0 || ENTRY_IS(t, 0, 0, 0, wide)) keeps(kind <= 1 || ENTRY_IS(t, TABLE, 0, 0, wide))
		keeps(kind <= 2 || ENTRY_IS(t, 2 * TABLE, 0, 0, wide)) keeps(kind <= 3 || ENTRY_IS(t, 3 * TABLE, 0, 0, wide))
		lessens(4 - kind)
	)
`);
r("	writes(bytes(t, size))\n\nSTEP void\nnarrow_steps(uint32_t *t, const Codes *dc, const Codes *ac)\nPROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE))\n", "	writes(bytes(t, size), seen_entry)\n\n/* Proof: z3; separate */\nSTEP void\nnarrow_steps(uint32_t *t, const Codes *dc, const Codes *ac)\nPROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE) TABLES_RIGHT(gives, t, dc, ac, 0))\n");
r("STEP void\nwide_steps(vec *t, const Codes *dc, const Codes *ac)\nPROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE))", "/* Proof: z3; separate */\nSTEP void\nwide_steps(vec *t, const Codes *dc, const Codes *ac)\nPROMISE(FOR_STEPS(sizeof(*t) * 4 * TABLE) TABLES_RIGHT(gives, (const uint32_t *) t, dc, ac, 1))");
// first_changes
r(" * which have no sums. codes: for first coefficients */\n", " * which have no sums. codes: for first coefficients. Proof: z3; separate */\n");
r("	writes(bytes(t, sizeof(*t) * TABLE))\n)\n{\n	int at = TABLE;\n	uint8_t k = 0;\n	for (int n = 1; n <= WINDOW; n++)\n	CODES_LOOP(n, k, at, WINDOW, bytes(t, sizeof(*t) * TABLE))\n		for (int i = 0; i < codes->counts[n] && at >= 1 << (WINDOW - n); i++, k++)\n		CODES_LOOP_INSIDE(i, k, at, codes->counts[n], WINDOW, bytes(t, sizeof(*t) * TABLE))\n		{\n			const int size = codes->symbols[k], rest = WINDOW - n - size;\n			at -= 1 << (WINDOW - n);\n			for (int j = 0; j < 1 << (WINDOW - n); j++)\n			COUNTS(j, 1 << (WINDOW - n), bytes(t, sizeof(*t) * TABLE))\n",
`	writes(bytes(t, sizeof(*t) * TABLE))
	gives(CHANGE_RIGHT(t, codes))
)
{
	known(int, ready, CODES_READY(codes));
	known(int, any, CHANGE_KNOWN(codes));
	known(int, place, PLACE_OF_REST(any_window, WINDOW));
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) * TABLE))
		keeps(n >= 1 && n <= WINDOW + 1 && at >= 0 && at <= TABLE)
		keeps(LENGTH_NEXT(codes, n, k, TABLE - at, WINDOW) && !(at & ((2 << WINDOW >> n) - 1)))
		keeps(!any || place < at || t[place] == ANY_CHANGE)
		lessens(WINDOW + 1 - n)
	)
		for (int i = 0; i < codes->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) * TABLE))
			keeps(i >= 0 && i <= codes->counts[n] && at >= 0 && at <= TABLE)
			keeps(COMES_NEXT(codes, n, i, k, TABLE - at, WINDOW) && !(at & ((1 << (WINDOW - n)) - 1)))
			keeps(!any || place < at || t[place] == ANY_CHANGE)
			lessens(codes->counts[n] - i)
		)
		{
			SAYS_FIRST_CODE(codes, n, i, k, TABLE - at);
			const int size = codes->symbols[k], rest = WINDOW - n - size;
			at -= 1 << (WINDOW - n);
			for (int j = 0; j < 1 << (WINDOW - n); j++)
			LOOP(
				writes(j, bytes(t, sizeof(*t) * TABLE))
				keeps(j >= 0 && j <= 1 << (WINDOW - n))
				keeps(!any || place < at || (place >= at + j && place < at + (1 << (WINDOW - n))) || t[place] == ANY_CHANGE)
				lessens((1 << (WINDOW - n)) - j)
			)
`);
r("	for (int i = 0; i < at; i++)\n	COUNTS(i, at, bytes(t, sizeof(*t) * TABLE))\n		t[i] = LONG_CHANGE;", "	for (int i = 0; i < at; i++)\n	LOOP(\n		writes(i, bytes(t, sizeof(*t) * TABLE))\n		keeps(i >= 0 && i <= at)\n		keeps(!any || (place >= i && place < at) || t[place] == ANY_CHANGE)\n		lessens(at - i)\n	)\n		t[i] = LONG_CHANGE;");
writeFileSync(f, t);
open("native/proofs/memory/lane-tables.h");
r("/* The rest of a long code. Only then there is a step to this table, see NO_STEP(). */", `/* What first_changes() has for the start of a block: how much the first coefficient changes, if that is in the window */
#define ANY_CHANGE (!any_first_code || any_first_size > MOST_DC || FIRST_FAR(any_first_size, any_first_code) ? LONG_CHANGE : \\
	EXTENDED(VALUE_BITS(any_window, any_first_size, any_first_code, WINDOW), any_first_size))
#define CHANGE_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && FIRST_CODE_IS(c))
#define CHANGE_RIGHT(t, c) (!CHANGE_KNOWN(c) || (t)[PLACE_OF_REST(any_window, WINDOW)] == ANY_CHANGE)

/* The rest of a long code. Only then there is a step to this table, see NO_STEP(). */`);
writeFileSync(f, t);
