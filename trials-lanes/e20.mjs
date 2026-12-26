import { readFileSync, writeFileSync } from "node:fs";
let f = "native/jpeg-coefficients.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r(`#define STATE(state, left) (state >= 0 && state < 4 && left >= 1 && left <= FEW_BITS)
`, `#define STATE(state, left) (state >= 0 && state < 4 && left >= 1 && left <= FEW_BITS)
#ifdef CBMC
#include "proofs/memory/few-tables.h"
#else
#define SAYS_FEW_FIRST(...) ((void) 0)
#endif
`);
r(`	writes(bytes(out, sizeof(*out) * n))
)
{
	*out = e;
	for (int i = 0; i < (n & ~1); i += 2)
	LOOP(writes(i, bytes(out, sizeof(*out) * n)) keeps(i >= 0 && i <= n && !(i & 1)) lessens(n - i))`, `	writes(bytes(out, sizeof(*out) * n))
	gives(!SEEN(n) || out[seen_entry] == e)
)
{
	*out = e;
	for (int i = 0; i < (n & ~1); i += 2)
	LOOP(
		writes(i, bytes(out, sizeof(*out) * n))
		keeps(i >= 0 && i <= n && !(i & 1))
		keeps((i <= seen_entry && seen_entry) || !SEEN(n) || out[seen_entry] == e)
		lessens(n - i)
	)`);
r(` * few_codes(). */
INLINE void
few_entries(`, ` * few_codes(). Proof: z3 */
INLINE void
few_entries(`);
r(`/* The entries for the lowest \`left\` bits of a window if they start with a code
 * of n bits,`, `/* In promises: any_window has this code, and everything is known about it. */
#define FEW_CODE (IS_WINDOW(any_window) && NO_FEW && FEW_MEANS(symbol, n, left, state) && \\
	FEW_BEHIND_IS(tails, state + 1, FEW_THEN(symbol, state), FEW_BEHIND(symbol, n, left, state)))
#define FEW_ENTRY (out[PLACE_OF_REST(any_window, left - n)] == any_few[state][left])

/* The entries for the lowest \`left\` bits of a window if they start with a code
 * of n bits,`);
r(`	writes(bytes(out, sizeof(*out) << (left - n)))
)
{`, `	writes(bytes(out, sizeof(*out) << (left - n)), seen_entry)
	gives(!FEW_CODE || FEW_ENTRY)
)
{`);
r(`at = state + 1 + run, tail = rest - size;
	if (`, `at = state + 1 + run, tail = rest - size;
	known(int, any, FEW_CODE);
	known(int, place, PLACE_OF_REST(any_window, left - n));
	SEE_ENTRY(PLACE_OF_REST(any_window, left - n));
	if (`);
r(`	for (int j = 0; j < 1 << size; j++)
	COUNTS(j, 1 << size, bytes(out, sizeof(*out) << (left - n)))
	{`, `	SEE_ENTRY(PLACE_OF_REST(any_window, tail));
	for (int j = 0; j < 1 << size; j++)
	LOOP(
		writes(j, bytes(out, sizeof(*out) << (left - n)))
		keeps(j >= 0 && j <= 1 << size)
		keeps(!any || place >> tail >= j || out[place] == any_few[state][left])
		lessens((1 << size) - j)
	)
	{`);
r(`			LOOP(writes(m, bytes(out, sizeof(*out) << (left - n))) keeps(m >= 0 && m <= 1 << tail && !(m & 1)) lessens((1 << tail) - m))`, `			LOOP(
				writes(m, bytes(out, sizeof(*out) << (left - n)))
				keeps(m >= 0 && m <= 1 << tail && !(m & 1))
				keeps(!any || place >= (j << tail) + m || out[place] == any_few[state][left])
				lessens((1 << tail) - m)
			)`);
r(` * if its code isn't complete. */
INLINE void
few_codes(`, ` * if its code isn't complete. Proof: z3 */
INLINE void
few_codes(`);
r(`	writes(bytes(out, sizeof(*out) << left))
)
{
	int at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	CODES_LOOP(n, k, at, left, bytes(out, sizeof(*out) << left))
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		CODES_LOOP_INSIDE(i, k, at, c->counts[n], left, bytes(out, sizeof(*out) << left))
		{
			at -=`, `	writes(bytes(out, sizeof(*out) << left), seen_entry)
	gives(!FEW_KNOWN(c, tails, state, left) || out[PLACE_OF_REST(any_window, left)] == any_few[state][left])
)
{
	known(int, ready, CODES_READY(c));
	known(int, any, FEW_KNOWN(c, tails, state, left));
	known(int, place, PLACE_OF_REST(any_window, left));
	int at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	LOOP(
		writes(n, k, at, bytes(out, sizeof(*out) << left), seen_entry)
		keeps(n >= 1 && n <= left + 1 && at >= 0 && at <= 1 << left)
		keeps(LENGTH_NEXT(c, n, k, (1 << left) - at, left))
		keeps(!any || place < at || out[place] == any_few[state][left])
		lessens(left + 1 - n)
	)
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(out, sizeof(*out) << left), seen_entry)
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << left)
			keeps(COMES_NEXT(c, n, i, k, (1 << left) - at, left))
			keeps(!any || place < at || out[place] == any_few[state][left])
			lessens(c->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(c, left, n, i, k, (1 << left) - at);
			at -=`);
r(`/* The table next[] for a state, after those behind it. tails: room for as much as
 * there is for all of them, which is not needed later */`, `/* The table next[] for a state, after those behind it. tails: room for as much as
 * there is for all of them, which is not needed later. Proof: z3 */`);
r(`	writes(whole(next), whole(tails))
)
{
	uint64_t *const here = tails + (state << FEW_BITS), *const behind = here + FEW_TABLE;
	for (int left = 1; left < FEW_BITS; left++)
	COUNTS(left, FEW_BITS, whole(tails))
`, `	writes(bytes(next + (state << FEW_BITS), sizeof(*next) * FEW_TABLE), bytes(tails + (state << FEW_BITS), sizeof(*tails) * FEW_TABLE), seen_entry)
	needs(!ALL_FEW(ac) || FEW_FROM(tails, state + 1))
	gives(!ALL_FEW(ac) || (FEW_FROM(tails, state) && FEW_NEXT_IS(next, state)))
)
{
	uint64_t *const here = tails + (state << FEW_BITS), *const behind = here + FEW_TABLE;
	for (int left = 1; left < FEW_BITS; left++)
	LOOP(
		writes(left, bytes(tails + (state << FEW_BITS), sizeof(*tails) * FEW_TABLE), seen_entry)
		keeps(left >= 1 && left <= FEW_BITS)
		keeps(!ALL_FEW(ac) || (FEW_FROM(tails, state + 1) && FEW_LESS(tails, state, left)))
		lessens(FEW_BITS - left)
	)
`);
r(`STEP void
few_table(Few *t`, `/* The codes and their lengths. Proof: z3 */
INLINE void
few_next_codes(uint16_t *t, const Codes *ac)
PROMISE(
	needs(object(t, sizeof(*t) * FEW_TABLE) && object(ac, sizeof(*ac)))
	writes(bytes(t, sizeof(*t) * FEW_TABLE))
	gives(!FEW_CODE_KNOWN(ac) || FEW_CODE_IS(t))
)
{
	known(int, ready, CODES_READY(ac));
	known(int, any, FEW_CODE_KNOWN(ac));
	known(int, place, PLACE_OF_REST(any_window, FEW_BITS));
	int at = FEW_TABLE;
	uint8_t k = 0;
	for (int n = 1; n <= FEW_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, sizeof(*t) * FEW_TABLE))
		keeps(n >= 1 && n <= FEW_BITS + 1 && at >= 0 && at <= FEW_TABLE)
		keeps(LENGTH_NEXT(ac, n, k, FEW_TABLE - at, FEW_BITS))
		keeps(!any || place < at || FEW_CODE_IS(t))
		lessens(FEW_BITS + 1 - n)
	)
		for (int i = 0; i < ac->counts[n] && at >= 1 << (FEW_BITS - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, sizeof(*t) * FEW_TABLE))
			keeps(i >= 0 && i <= ac->counts[n] && at >= 0 && at <= FEW_TABLE)
			keeps(COMES_NEXT(ac, n, i, k, FEW_TABLE - at, FEW_BITS))
			keeps(!any || place < at || FEW_CODE_IS(t))
			lessens(ac->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(ac, FEW_BITS, n, i, k, FEW_TABLE - at);
			const int stop = at - (1 << (FEW_BITS - n));
			while (at > stop)
			LOOP(
				writes(at, bytes(t, sizeof(*t) * FEW_TABLE))
				keeps(at >= stop && at <= entered(at))
				keeps(!any || place < at || FEW_CODE_IS(t))
				lessens(at - stop)
			)
				t[--at] = n << 8 | ac->symbols[k];
		}
	memset(t, 0, sizeof(*t) * at);
}

/* The bits of first coefficients. Proof: z3 */
INLINE void
few_first_bits(uint8_t *t, const Codes *dc)
PROMISE(
	needs(object(t, 1 << FEW_DC_BITS) && object(dc, sizeof(*dc)))
	writes(bytes(t, 1 << FEW_DC_BITS))
	gives(!CHANGE_KNOWN(dc) || FEW_FIRST_IS(t))
)
{
	known(int, ready, CODES_READY(dc));
	known(int, any, CHANGE_KNOWN(dc));
	int at = 1 << FEW_DC_BITS;
	uint8_t k = 0;
	for (int n = 1; n <= FEW_DC_BITS; n++)
	LOOP(
		writes(n, k, at, bytes(t, 1 << FEW_DC_BITS))
		keeps(n >= 1 && n <= FEW_DC_BITS + 1 && at >= 0 && at <= 1 << FEW_DC_BITS)
		keeps(LENGTH_NEXT(dc, n, k, (1 << FEW_DC_BITS) - at, FEW_DC_BITS))
		keeps(!any || FEW_FIRST_PLACE < at || FEW_FIRST_IS(t))
		lessens(FEW_DC_BITS + 1 - n)
	)
		for (int i = 0; i < dc->counts[n] && at >= 1 << (FEW_DC_BITS - n); i++, k++)
		LOOP(
			writes(i, k, at, bytes(t, 1 << FEW_DC_BITS))
			keeps(i >= 0 && i <= dc->counts[n] && at >= 0 && at <= 1 << FEW_DC_BITS)
			keeps(COMES_NEXT(dc, n, i, k, (1 << FEW_DC_BITS) - at, FEW_DC_BITS))
			keeps(!any || FEW_FIRST_PLACE < at || FEW_FIRST_IS(t))
			lessens(dc->counts[n] - i)
		)
		{
			SAYS_FEW_FIRST(dc, n, i, k, (1 << FEW_DC_BITS) - at);
			at -= 1 << (FEW_DC_BITS - n);
			memset(t + at, dc->symbols[k] <= MOST_DC ? n + dc->symbols[k] : NO_LENGTH, 1 << (FEW_DC_BITS - n));
		}
	memset(t, NO_LENGTH, at);
}

/* Proof: z3 */
STEP void
few_table(Few *t`);
{ const a = t.indexOf("	writes(whole(t), whole(tails))\n)"), b = t.indexOf("/* What the tables have for the next bits. It can be anything. */");
t = t.slice(0, a) + `	writes(whole(t), whole(tails), seen_entry)
	gives(!ALL_FEW(ac) || (FEW_NEXT_IS(t->next, 0) && FEW_NEXT_IS(t->next, 1) && FEW_NEXT_IS(t->next, 2) && FEW_NEXT_IS(t->next, 3)))
	gives(!FEW_CODE_KNOWN(ac) || FEW_CODE_IS(t->code))
	gives(!CHANGE_KNOWN(dc) || FEW_FIRST_IS(t->dc))
)
{
	for (int state = 3; state >= 0; state--)
	LOOP(
		writes(state, bytes(t->next, sizeof(t->next)), whole(tails), seen_entry)
		keeps(state >= -1 && state <= 3)
		keeps(!ALL_FEW(ac) || FEW_FROM(tails, state + 1))
		keeps(!ALL_FEW(ac) || ((state >= 0 || FEW_NEXT_IS(t->next, 0)) && (state >= 1 || FEW_NEXT_IS(t->next, 1)) && (state >= 2 || FEW_NEXT_IS(t->next, 2)) && (state >= 3 || FEW_NEXT_IS(t->next, 3))))
		lessens(state + 1)
	)
		few_state(t->next, ac, tails, state);
	few_next_codes(t->code, ac);
	few_first_bits(t->dc, dc);
}

` + t.slice(b); }
writeFileSync(f, t);
