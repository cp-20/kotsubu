import { readFileSync, writeFileSync } from "node:fs";
let f = "native/jpeg-steps.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
// ---- the start of a block
r("/* The entries for the start of a block, if it has a code with n bits for a\n * first coefficient of this size */\n", `/* In promises: the same as above, for a code of a first coefficient */
#define FIRST_NEXT ENTRY_BEHIND(FIRST_LEFT(size, n))
#define FIRST_IS(t, place) ENTRY_IS(t, place, FIRST_SAYS(any_window, size, n, STEP_IN(tails, FIRST_NEXT, wide), SHOWN_IN(tails, FIRST_NEXT), wide), \\
	(wide) ? FIRST_SHOWN(size, n, STEP_IN(tails, FIRST_NEXT, wide), SHOWN_IN(tails, FIRST_NEXT), wide) : 0, wide)
#define FIRST_KNOWN (IS_WINDOW(any_window) && MOST_HOLDS(most[FIRST_LEFT(size, n)], STEP_IN(tails, FIRST_NEXT, wide), SHOWN_IN(tails, FIRST_NEXT), wide))

/* The entries for the start of a block, if it has a code with n bits for a
 * first coefficient of this size. Proof: z3; separate; cases WIDE_TABLE */
`);
r("	needs(object(most, sizeof(*most) * (WINDOW + 1)))\n	writes(NEW_ENTRIES(out, 1 << (WINDOW - n)))\n)\n{\n	const int left = WINDOW - n, used = n + size, tail = left - size;\n", "	needs(object(most, sizeof(*most) * (WINDOW + 1)))\n	writes(NEW_ENTRIES(out, 1 << (WINDOW - n)), seen_entry)\n	gives(!FIRST_KNOWN || FIRST_IS(out, PLACE_OF_REST(any_window, WINDOW - n)))\n)\n{\n	KNOW_WIDTH();\n	const int left = WINDOW - n, used = n + size, tail = left - size;\n	SEE_ENTRY(PLACE_OF_REST(any_window, left));\n");
r("	else\n		for (int j = 0; j < 1 << size; j++)\n		COUNTS(j, 1 << size, NEW_ENTRIES(out, 1 << left))\n			copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,\n				both_steps(first_change(extend(~j & ((1 << size) - 1), size), wide), new_step(used, used, 1, KIND, wide)), wide);\n",
"	else {\n		SEE_ENTRY(PLACE_OF_REST(any_window, tail));\n		for (int j = 0; j < 1 << size; j++)\n		LOOP(\n			writes(j, NEW_ENTRIES(out, 1 << left))\n			keeps(j >= 0 && j <= 1 << size)\n			keeps(!FIRST_KNOWN || PLACE_OF_REST(any_window, left) >> tail >= j || FIRST_IS(out, PLACE_OF_REST(any_window, left)))\n			lessens((1 << size) - j)\n		)\n			copy_steps(out + ENTRIES(j << tail), tails + ENTRIES(1 << tail), 1 << tail, most[tail], 1, 0,\n				both_steps(first_change(extend(~j & ((1 << size) - 1), size), wide), new_step(used, used, 1, KIND, wide)), wide);\n	}\n");
r("INLINE void\nfirst_steps(", "/* Proof: z3; separate; cases WIDE_TABLE */\nINLINE void\nfirst_steps(");
r("	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))\n	writes(NEW_ENTRIES(out, TABLE))\n)\n{\n	int at = TABLE;\n	uint8_t k = 0;\n	for (int n = 1; n <= WINDOW; n++)\n	CODES_LOOP(n, k, at, WINDOW, NEW_ENTRIES(out, TABLE))\n		for (int i = 0; i < dc->counts[n] && at >= 1 << (WINDOW - n); i++, k++)\n		CODES_LOOP_INSIDE(i, k, at, dc->counts[n], WINDOW, NEW_ENTRIES(out, TABLE))\n		{\n			at -= 1 << (WINDOW - n);",
`	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!STARTS_KNOWN(dc, tails, most, wide) || START_IS(out, PLACE_OF_REST(any_window, WINDOW), wide))
)
{
	KNOW_WIDTH();
	known(int, ready, CODES_READY(dc));
	known(int, any, STARTS_KNOWN(dc, tails, most, wide));
	known(int, place, PLACE_OF_REST(any_window, WINDOW));
	int at = TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(
		writes(n, k, at, NEW_ENTRIES(out, TABLE), seen_entry)
		keeps(n >= 1 && n <= WINDOW + 1 && at >= 0 && at <= TABLE)
		keeps(LENGTH_NEXT(dc, n, k, TABLE - at, WINDOW) && !(at & ((2 << WINDOW >> n) - 1)))
		keeps(!any || place < at || START_IS(out, place, wide))
		lessens(WINDOW + 1 - n)
	)
		for (int i = 0; i < dc->counts[n] && at >= 1 << (WINDOW - n); i++, k++)
		LOOP(
			writes(i, k, at, NEW_ENTRIES(out, TABLE), seen_entry)
			keeps(i >= 0 && i <= dc->counts[n] && at >= 0 && at <= TABLE)
			keeps(COMES_NEXT(dc, n, i, k, TABLE - at, WINDOW) && !(at & ((1 << (WINDOW - n)) - 1)))
			keeps(!any || place < at || START_IS(out, place, wide))
			lessens(dc->counts[n] - i)
		)
		{
			SAYS_FIRST_CODE(dc, n, i, k, TABLE - at);
			at -= 1 << (WINDOW - n);`);
r("	for (int i = 0; i < at; i++)\n	COUNTS(i, at, NEW_ENTRIES(out, TABLE))\n		fill_steps(out + ENTRIES(i), 1, 0, UNKNOWN, wide);", "	SEE_ENTRY(0);\n	for (int i = 0; i < at; i++)\n	LOOP(\n		writes(i, NEW_ENTRIES(out, TABLE))\n		keeps(i >= 0 && i <= at)\n		keeps(!any || (place >= i && place < at) || START_IS(out, place, wide))\n		lessens(at - i)\n	)\n		fill_steps(out + ENTRIES(i), 1, 0, UNKNOWN, wide);");
// ---- the rest of a code
r("/* The rest of a long code: its last bits, and what they mean */\nINLINE void\nrest_entries(", "/* The rest of a long code: its last bits, and what they mean. Proof: z3; separate; cases WIDE_TABLE */\nINLINE void\nrest_entries(");
r("	SOME_ENTRIES(out, TABLE)\n	writes(NEW_ENTRIES(out, TABLE))\n)\n{\n	const int run = symbol >> 4, size = symbol & 15, used = bits + size, passed = run + 1;\n", `	SOME_ENTRIES(out, TABLE)
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!IS_WINDOW(any_window) || (any_window >> (WINDOW - bits) == code ? ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(symbol, bits, wide), REST_SHOWN(symbol), wide) :
		ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), before(STEP_IN(out, PLACE_OF_REST(any_window, WINDOW), wide)), before(SHOWN_IN(out, (wide) ? PLACE_OF_REST(any_window, WINDOW) : 0)), wide)))
)
{
	KNOW_WIDTH();
	const int run = symbol >> 4, size = symbol & 15, used = bits + size, passed = run + 1;
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW) - (((1 << bits) - 1 - code) << (WINDOW - bits)));
`);
r("INLINE void\nrest_steps(", "/* Proof: z3; separate; cases WIDE_TABLE */\nINLINE void\nrest_steps(");
r("	needs(object(ac, sizeof(*ac)))\n	writes(NEW_ENTRIES(out, TABLE))\n)\n{\n	const int ones = ones_of(ac);\n	uint8_t k = 0;\n	for (int n = 1; n <= WINDOW; n++)\n	LOOP(writes(n, k) keeps(n >= 1 && n <= WINDOW + 1) lessens(WINDOW + 1 - n))",
`	needs(object(ac, sizeof(*ac)))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!RESTS_KNOWN(ac) || REST_RIGHT(out, any_rest_code, wide))
)
{
	KNOW_WIDTH();
	known(int, ready, CODES_READY(ac));
	known(int, any, RESTS_KNOWN(ac));
	const int ones = ones_of(ac);
	uint8_t k = 0;
	for (int n = 1; n <= WINDOW; n++)
	LOOP(writes(n, k) keeps(n >= 1 && n <= WINDOW + 1 && (!ready || k == (uint8_t) BEFORE_IT(ac, n))) lessens(WINDOW + 1 - n))`);
r("	fill_steps(out, TABLE, 0, UNKNOWN, wide);\n	for (int n = WINDOW + 1; n <= 16; n++)\n	LOOP(writes(n, k, NEW_ENTRIES(out, TABLE)) keeps(n > WINDOW && n <= 17) lessens(17 - n))\n		for (int i = 0; i < ac->counts[n]; i++, k++)\n		LOOP(writes(i, k, NEW_ENTRIES(out, TABLE)) keeps(i >= 0 && i <= ac->counts[n]) lessens(ac->counts[n] - i))",
`	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW));
	fill_steps(out, TABLE, 0, UNKNOWN, wide);
	for (int n = WINDOW + 1; n <= 16; n++)
	LOOP(
		writes(n, k, NEW_ENTRIES(out, TABLE), seen_entry)
		keeps(n > WINDOW && n <= 17 && (!ready || k == (uint8_t) NUMBER_AFTER(ac, n - 1)))
		keeps(!any || REST_RIGHT(out, any_rest_code < n ? any_rest_code : 0, wide))
		lessens(17 - n)
	)
		for (int i = 0; i < ac->counts[n]; i++, k++)
		LOOP(
			writes(i, k, NEW_ENTRIES(out, TABLE), seen_entry)
			keeps(i >= 0 && i <= ac->counts[n] && (!ready || k == (uint8_t) (NUMBER_AFTER(ac, n - 1) + i)))
			keeps(!any || REST_RIGHT(out, any_rest_code < n || (any_rest_code == n && REST_NUMBER(ac, n) < i) ? any_rest_code : 0, wide))
			lessens(ac->counts[n] - i)
		)`);
// ---- all of them
r("INLINE void\nbuild_steps(uint32_t *t, const Codes *dc, const Codes *ac, int wide)\n{", `/* The tables for less bits, one behind the other. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
shorter_steps(uint32_t *tails, Most *most, const Codes *ac, int wide)
PROMISE(
	SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(ac, sizeof(*ac)) && most[0].passed == 0 && most[0].reach == 0)
	writes(NEW_ENTRIES(tails, TABLE), whole(most), seen_entry)
	gives(!ALL_KNOWN(ac, wide) || EACH_LESS(LESS_IS, tails, most, WINDOW, wide))
)
{
	KNOW_WIDTH();
	known(int, any, ALL_KNOWN(ac, wide));
	SEE_ENTRY(0);
	fill_steps(tails + ENTRIES(1), 1, 0, 0, wide);
	for (int left = 1; left < WINDOW; left++)
	LOOP(
		writes(left, whole(most), NEW_ENTRIES(tails, TABLE), seen_entry)
		keeps(left >= 1 && left <= WINDOW)
		keeps(!any || EACH_LESS(LESS_IS, tails, most, left, wide))
		lessens(WINDOW - left)
	)
		code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);
}

/* The last bits of a value, and what follows them. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
later_steps(uint32_t *out, const uint32_t *tails, const Most *most, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!LATER_KNOWN(tails, most, wide) || LATER_IS(out, wide))
)
{
	KNOW_WIDTH();
	enum { TAIL = TABLE >> LATER };
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW - LATER));
	for (int j = 0; j < 1 << LATER; j++)
	LOOP(
		writes(j, NEW_ENTRIES(out, TABLE))
		keeps(j >= 0 && j <= 1 << LATER)
		keeps(!LATER_KNOWN(tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) >= j || LATER_IS(out, wide))
		lessens((1 << LATER) - j)
	)
		copy_steps(out + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
}

INLINE void
build_steps(uint32_t *t, const Codes *dc, const Codes *ac, int wide)
{`);
r("	fill_steps(tails + ENTRIES(1), 1, 0, 0, wide);\n	for (int left = 1; left < WINDOW; left++)\n	LOOP(writes(left, whole(most), NEW_ENTRIES(t, 4 * TABLE)) keeps(left >= 1 && left <= WINDOW) lessens(WINDOW - left))\n		code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);\n	code_steps(t", "	shorter_steps(tails, most, ac, wide);\n	code_steps(t");
r("\n	enum { TAIL = TABLE >> LATER };\n	for (int j = 0; j < 1 << LATER; j++)\n	COUNTS(j, 1 << LATER, NEW_ENTRIES(t, 4 * TABLE))\n		copy_steps(later + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);\n", "	later_steps(later, tails, most, wide);\n");
r("#define SAYS_LANE_CODE(...) ((void) 0)\n", "#define SAYS_LANE_CODE(...) ((void) 0)\n#define SAYS_FIRST_CODE(...) ((void) 0)\n");
writeFileSync(f, t);
f = "native/proofs/memory/lane-tables.h"; t = readFileSync(f, "utf8");
r("#define SAYS_LANE_CODE(...) says_lane_code(__VA_ARGS__)\n", `#define SAYS_LANE_CODE(...) says_lane_code(__VA_ARGS__)
#define SAYS_FIRST_CODE(...) says_first_code(__VA_ARGS__)
/* The code of a first coefficient at the start of any_window, and the long code whose rest any_window is. 0: there is none. */
extern int any_first_code, any_first_size, any_rest_code, any_rest_symbol;
`);
t = t.trimEnd() + `

/* ---- All tables ---- */

/* The codes in any_window for each number of its lowest bits */
#define ALL_KNOWN(c, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && EACH_REST(ANY_STEP_IS, c, wide))
/* All tables for fewer bits than this are right. */
#define LESS_IS(r, t, most, left, wide) ((r) >= (left) || BEHIND_IS(t, most, r, wide))
#define EACH_LESS(F, ...) (F(0, __VA_ARGS__) && EACH_REST(F, __VA_ARGS__))

/* The start of a block */
#define FIRST_CODE_IS(c) (any_first_code == 0 ? REST_NEXT(any_window, WINDOW) >= (int) (c)->limit[WINDOW] : \\
	any_first_code >= 1 && any_first_code <= WINDOW && HAS_LENGTH(c, REST_NEXT(any_window, WINDOW), any_first_code) && any_first_size == SYMBOL_OF(c, REST_NEXT(any_window, WINDOW), any_first_code))
#define ANY_FIRST_LEFT (any_first_code ? FIRST_LEFT(any_first_size, any_first_code) : 0)
#define STARTS_KNOWN(c, t, most, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && FIRST_CODE_IS(c) && BEHIND_IS(t, most, ANY_FIRST_LEFT, wide))
#define START_STEP(wide) (any_first_code ? FIRST_SAYS(any_window, any_first_size, any_first_code, any_step[ANY_FIRST_LEFT], any_shown[ANY_FIRST_LEFT], wide) : UNKNOWN_STEP(wide))
#define START_SHOWN(wide) (any_first_code ? FIRST_SHOWN(any_first_size, any_first_code, any_step[ANY_FIRST_LEFT], any_shown[ANY_FIRST_LEFT], wide) : 0)
#define START_IS(t, place, wide) ENTRY_IS(t, place, START_STEP(wide), START_SHOWN(wide), wide)

/* The rest of a long code. Only then there is a step to this table, see NO_STEP(). */
#define LONG_CODES(c) (ONES_OF(c) < WINDOW && ONES_OF(c) >= 16 - WINDOW)
#define REST_CODE_IS(c) (any_rest_code == 0 ? BEHIND_ONES(any_window, ONES_OF(c)) < (int) (c)->limit[WINDOW] || HAS_NONE(c, BEHIND_ONES(any_window, ONES_OF(c))) : \\
	any_rest_code > WINDOW && HAS_LENGTH(c, BEHIND_ONES(any_window, ONES_OF(c)), any_rest_code) && any_rest_symbol == SYMBOL_OF(c, BEHIND_ONES(any_window, ONES_OF(c)), any_rest_code))
#define RESTS_KNOWN(c) (CODES_READY(c) && IS_WINDOW(any_window) && LONG_CODES(c) && REST_CODE_IS(c))
/* Which of the codes with n bits it is */
#define REST_NUMBER(c, n) ((BEHIND_ONES(any_window, ONES_OF(c)) - (int) (c)->limit[(n) - 1]) >> (16 - (n)))
/* The entry has a code with so many bits, or none. */
#define REST_RIGHT(t, n, wide) ((n) ? ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(any_rest_symbol, (n) - ones_of(ac), wide), REST_SHOWN(any_rest_symbol), wide) : \\
	ENTRY_IS(t, PLACE_OF_REST(any_window, WINDOW), UNKNOWN_STEP(wide), 0, wide))

/* The last bits of a value */
#define LATER_KNOWN(t, most, wide) (IS_WINDOW(any_window) && BEHIND_IS(t, most, WINDOW - LATER, wide))
#define LATER_IS(t, wide) COPY_IS(t, PLACE_OF_REST(any_window, WINDOW), 0, 0, LATER_STEP(wide), any_step[WINDOW - LATER], any_shown[WINDOW - LATER], wide)

#ifdef CBMC
/* Like says_lane_code(), for a first coefficient. Proof: z3 */
static void
says_first_code(const Codes *c, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && n >= 1 && n <= WINDOW && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - WINDOW)) + (i << (WINDOW - n))))
	writes()
	gives(!CODES_READY(c) || !IS_WINDOW(any_window) || !FIRST_CODE_IS(c) || any_window < at || any_window >= at + (1 << (WINDOW - n)) ||
		(any_first_code == n && any_first_size == c->symbols[k]))
)
{
	(void) c;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
#endif
`;
t = t.replace("(n) - ones_of(ac), wide), REST_SHOWN", "(n) - ONES_OF(ac), wide), REST_SHOWN"); writeFileSync(f, t);
