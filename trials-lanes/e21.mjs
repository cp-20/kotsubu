import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
r(`/* What to do for the lowest \`left\` bits of a window, if there is a code of`, `/* In promises: whether these entries of a table include that of any_window */
#define IS_FROM(at, place, n) ((place) >= (at) && (place) < (at) + (n))

/* Put the entries of code k, which has n bits, into the table, from \`at\` on. Returns
 * what they have at most. Proof: z3; separate; cases WIDE_TABLE */
INLINE Most
one_code(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *c, int k, int n, int left, int at, int wide)
PROMISE(
	needs(left >= 1 && left <= WINDOW && n >= 1 && n <= left && k >= 0 && k < 256 && at >= 0 && at <= (1 << left) - (1 << (left - n)))
	SOME_ENTRIES(out, 1 << left) SOME_ENTRIES(tails, 1 << left)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(c, sizeof(*c)))
	needs(!STEPS_KNOWN(c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || (any_code[left] == n && any_symbol[left] == c->symbols[k]))
	needs(!STEPS_KNOWN(c, tails, most, left, wide) || PLACE_OF_REST(any_window, left) < at + (1 << (left - n)) || ALL_RIGHT)
	writes(NEW_ENTRIES(out, 1 << left), seen_entry)
	gives(!STEPS_KNOWN(c, tails, most, left, wide) || PLACE_OF_REST(any_window, left) < at || ALL_RIGHT)
	gives(!STEPS_KNOWN(c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || left == WINDOW || MOST_ABOVE(returned, any_step[left], any_shown[left], wide))
	gives(!STEPS_KNOWN(c, tails, most, left, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, left), 1 << (left - n)) || SHIFT_FITS(any_step[left], left, wide))
)
{
	KNOW_WIDTH();
	return code_entries(out + ENTRIES(at), tails, most, c->symbols[k], n, left, wide);
}

/* What to do for the lowest \`left\` bits of a window, if there is a code of`);
r("code_entries(out + ENTRIES(at), tails, most, c->symbols[k], n, left, wide);\n			all", "one_code(out, tails, most, c, k, n, left, at, wide);\n			all");
r(`/* Proof: z3; separate; cases WIDE_TABLE */
INLINE void
first_steps(`, `/* The same as one_code() for a first coefficient. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
one_first(uint32_t *out, const uint32_t *tails, const Most *most, const Codes *dc, int k, int n, int at, int wide)
PROMISE(
	needs(n >= 1 && n <= WINDOW && k >= 0 && k < 256 && at >= 0 && at <= TABLE - (TABLE >> n))
	SOME_ENTRIES(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && object(dc, sizeof(*dc)))
	needs(!STARTS_KNOWN(dc, tails, most, wide) || !IS_FROM(at, PLACE_OF_REST(any_window, WINDOW), TABLE >> n) || (any_first_code == n && any_first_size == dc->symbols[k]))
	needs(!STARTS_KNOWN(dc, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) < at + (TABLE >> n) || START_IS(out, PLACE_OF_REST(any_window, WINDOW), wide))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!STARTS_KNOWN(dc, tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) < at || START_IS(out, PLACE_OF_REST(any_window, WINDOW), wide))
)
{
	KNOW_WIDTH();
	first_entries(out + ENTRIES(at), tails, most, dc->symbols[k], n, wide);
}

/* Proof: z3; separate; cases WIDE_TABLE */
INLINE void
first_steps(`);
r("first_entries(out + ENTRIES(at), tails, most, dc->symbols[k], n, wide);\n		}", "one_first(out, tails, most, dc, k, n, at, wide);\n		}");
r(`/* The last bits of a value, and what follows them.`, `/* One of 1 << LATER groups of entries for that. Proof: z3; separate; cases WIDE_TABLE */
INLINE void
some_later(uint32_t *out, const uint32_t *tails, const Most *most, int j, int wide)
PROMISE(
	SOME_ENTRIES(out, TABLE) SOME_ENTRIES(tails, TABLE)
	needs(object(most, sizeof(*most) * (WINDOW + 1)) && j >= 0 && j < 1 << LATER)
	needs(!LATER_KNOWN(tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) >= j || LATER_IS(out, wide))
	writes(NEW_ENTRIES(out, TABLE), seen_entry)
	gives(!LATER_KNOWN(tails, most, wide) || PLACE_OF_REST(any_window, WINDOW) >> (WINDOW - LATER) > j || LATER_IS(out, wide))
)
{
	KNOW_WIDTH();
	enum { TAIL = TABLE >> LATER };
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW - LATER));
	copy_steps(out + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
}

/* The last bits of a value, and what follows them.`);
r(`	enum { TAIL = TABLE >> LATER };
	SEE_ENTRY(PLACE_OF_REST(any_window, WINDOW - LATER));
	for (int j = 0; j < 1 << LATER; j++)
	LOOP(
		writes(j, NEW_ENTRIES(out, TABLE))`, `	for (int j = 0; j < 1 << LATER; j++)
	LOOP(
		writes(j, NEW_ENTRIES(out, TABLE), seen_entry)`);
r(`		copy_steps(out + ENTRIES(j * TAIL), tails + ENTRIES(TAIL), TAIL, most[WINDOW - LATER], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
}

INLINE`, `		some_later(out, tails, most, j, wide);
}

INLINE`);
t = t.replace("/* The last bits of a value, and what follows them.", "/* The last bits of a value, and what follows them.");
r("/* The tables for less bits, one behind the other. Proof: z3; separate; cases WIDE_TABLE */", "/* The tables for less bits, one behind the other. Proof: any-tables; z3; separate; cases WIDE_TABLE */");
writeFileSync(f, t);
open("native/proofs/memory/lane-tables.h");
r("/* All tables for fewer bits than this are right. */", `/* For functions that only pass this on, it can be any property. */
#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_all_known(const Codes *c, int wide);
#undef ALL_KNOWN
#define ALL_KNOWN __CPROVER_uninterpreted_all_known
#endif
/* All tables for fewer bits than this are right. */`);
writeFileSync(f, t);
