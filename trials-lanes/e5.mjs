import { readFileSync, writeFileSync } from "node:fs";
let f = "native/jpeg-steps.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r(" * go on behind the window. */\nINLINE void\ncode_steps(", " * go on behind the window. Proof: z3; cases WIDE_TABLE */\nINLINE void\ncode_steps(");
r("/* What to do for the lowest `left` bits of a window, if there is a code of", "/* In promises: the entry for any_window is right, and `all` and `far` belong in a Most for it. */\n#define ALL_RIGHT ENTRY_IS(out, PLACE_OF_REST(any_window, left), any_step[left], any_shown[left], wide)\n#define ALL_MOST(all, far) (PASSED_BY(any_step[left], wide) <= (all) && (!wide || (far) >= SHOWN || !(any_shown[left] << 8 * ((far) < SHOWN ? (far) : 0))))\n\n/* What to do for the lowest `left` bits of a window, if there is a code of");
r("	writes(NEW_ENTRIES(out, 1 << left), most[left])\n)\n{\n	int all = 0, far = 0, at = 1 << left;\n	uint8_t k = 0;\n	for (int n = 1; n <= left; n++)\n	CODES_LOOP(n, k, at, left, all, far, NEW_ENTRIES(out, 1 << left))\n		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)\n		CODES_LOOP_INSIDE(i, k, at, c->counts[n], left, all, far, NEW_ENTRIES(out, 1 << left))\n		{\n			at -= 1 << (left - n);",
`	writes(NEW_ENTRIES(out, 1 << left), most[left], seen_entry)
	gives(!STEPS_KNOWN(c, tails, most, left, wide) || ALL_RIGHT)
	gives(!STEPS_KNOWN(c, tails, most, left, wide) || left == WINDOW || ALL_MOST(most[left].passed, most[left].reach))
)
{
	KNOW_WIDTH();
	known(int, ready, CODES_READY(c));
	known(int, any, STEPS_KNOWN(c, tails, most, left, wide));
	known(int, place, PLACE_OF_REST(any_window, left));
	int all = 0, far = 0, at = 1 << left;
	uint8_t k = 0;
	for (int n = 1; n <= left; n++)
	LOOP(
		writes(n, k, at, all, far, NEW_ENTRIES(out, 1 << left), seen_entry)
		keeps(n >= 1 && n <= left + 1 && at >= 0 && at <= 1 << left && all >= 0 && far >= 0)
		keeps(LENGTH_NEXT(c, n, k, (1 << left) - at, left) && !(at & ((2 << left >> n) - 1)))
		keeps(!any || place < at || ALL_RIGHT)
		keeps(!any || place < at || left == WINDOW || ALL_MOST(all, far))
		lessens(left + 1 - n)
	)
		for (int i = 0; i < c->counts[n] && at >= 1 << (left - n); i++, k++)
		LOOP(
			writes(i, k, at, all, far, NEW_ENTRIES(out, 1 << left), seen_entry)
			keeps(i >= 0 && i <= c->counts[n] && at >= 0 && at <= 1 << left && all >= 0 && far >= 0)
			keeps(COMES_NEXT(c, n, i, k, (1 << left) - at, left) && !(at & ((1 << (left - n)) - 1)))
			keeps(!any || place < at || ALL_RIGHT)
			keeps(!any || place < at || left == WINDOW || ALL_MOST(all, far))
			lessens(c->counts[n] - i)
		)
		{
			SAYS_LANE_CODE(c, left, n, i, k, (1 << left) - at);
			at -= 1 << (left - n);`);
r("	for (int i = 0; i < at; i++)\n	COUNTS(i, at, NEW_ENTRIES(out, 1 << left))\n		fill_steps(out + ENTRIES(i), 1, 0, longer, wide);", "	SEE_ENTRY(0);\n	for (int i = 0; i < at; i++)\n	LOOP(\n		writes(i, NEW_ENTRIES(out, 1 << left))\n		keeps(i >= 0 && i <= at)\n		keeps(!any || (place >= i && place < at) || ALL_RIGHT)\n		lessens(at - i)\n	)\n		fill_steps(out + ENTRIES(i), 1, 0, longer, wide);");
r("#define SEE_ENTRY(i) ((void) 0)\n#endif", "#define SEE_ENTRY(i) ((void) 0)\n#define SAYS_LANE_CODE(...) ((void) 0)\n#endif");
writeFileSync(f, t);
f = "native/proofs/memory/lane-tables.h"; t = readFileSync(f, "utf8");
t = t.replace(/#define SEE_ENTRY\(i\) \(seen_entry = \(i\)\)\n#else\n#define SEE_ENTRY\(i\) \(\(void\) 0\)\n#endif/, "#define SEE_ENTRY(i) (seen_entry = (i))\n#define SAYS_LANE_CODE(...) says_lane_code(__VA_ARGS__)\n#endif");
t = t.trimEnd() + `
/* What is known about any_window for its lowest \`left\` bits: the codes, and that the entry and the Most for what follows
 * the first code are right. Entry 1 is for no bits. */
#define NOTHING_LEFT (any_step[0] == 0 && any_shown[0] == 0)
#define BEHIND_IS(t, most, b, wide) (ENTRY_IS(t, ENTRY_BEHIND(b), any_step[b], any_shown[b], wide) && MOST_HOLDS((most)[b], any_step[b], any_shown[b], wide))
#define STEPS_KNOWN(c, t, most, left, wide) (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && ANY_STEP_IS(left, c, wide) && \\
	BEHIND_IS(t, most, ANY_BEHIND(left, wide), wide))

#ifdef CBMC
/* If any_window has one of the entries for code k, that is the code which its lowest bits begin with. at: how many entries
 * the codes in front of it have. Proof: z3 */
static void
says_lane_code(const Codes *c, int left, int n, int i, uint8_t k, int at)
PROMISE(
	needs(object(c, sizeof(*c)) && left >= 1 && left <= WINDOW && n >= 1 && n <= left && i >= 0 && i < c->counts[n])
	needs(!CODES_READY(c) || (k == (uint8_t) (BEFORE_IT(c, n) + i) && at == (LOWEST_OF(c, n) >> (16 - left)) + (i << (left - n))))
	writes()
	gives(!CODES_READY(c) || !IS_WINDOW(any_window) || !CODE_IS(left, c, any_window, any_code, any_symbol) ||
		REST(any_window, left) < at || REST(any_window, left) >= at + (1 << (left - n)) || (any_code[left] == n && any_symbol[left] == c->symbols[k]))
)
{
	(void) c;
	(void) left;
	(void) n;
	(void) i;
	(void) k;
	(void) at;
}
#endif
`; writeFileSync(f, t);
