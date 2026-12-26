import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/proofs/memory/few-tables.h");
{ const a = t.indexOf("/* Everything about any_window. For"), b = t.indexOf("/* The tables that are used */");
t = t.slice(0, a) + `/* Everything about any_window for a state. For functions that only pass this on, it can be any property. */
#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_all_few(const Codes *c, int state);
#define ALL_FEW __CPROVER_uninterpreted_all_few
#else
#define ALL_FEW(c, state) (CODES_READY(c) && IS_WINDOW(any_window) && NO_FEW && EACH_REST(ANY_FEW_IS, c, state))
#endif
/* The tables of a state for fewer bits than \`left\` are right, and all of them from a state on. */
#define FEW_LESS_IS(r, tails, state, left) ((r) >= (left) || (tails)[FEW_PLACE(state, 0, r)] == any_few[state][r])
#define FEW_LESS(tails, state, left) EACH_REST(FEW_LESS_IS, tails, state, left)
#define FEW_FROM(tails, state) (((state) > 1 || FEW_LESS(tails, 1, FEW_BITS)) && ((state) > 2 || FEW_LESS(tails, 2, FEW_BITS)) && ((state) > 3 || FEW_LESS(tails, 3, FEW_BITS)))
` + t.slice(b); }
writeFileSync(f, t);
open("native/jpeg-coefficients.h");
r(`			few_entries(out + at, tails, c->symbols[k], state, n, left);
		}
	memset(out, 0, sizeof(*out) * at);
}
`, `			few_entries(out + at, tails, c->symbols[k], state, n, left);
		}
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, bytes(out, sizeof(*out) << left))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || out[place] == any_few[state][left])
		lessens(at - i)
	)
		out[i] = 0;
}

/* The same for one of the tables behind each other. Proof: z3; cases STATE_NUMBER:4 */
INLINE void
few_shorter(uint64_t *tails, const Codes *ac, int state, int left)
PROMISE(
	needs(state >= 0 && state < 4 && left >= 1 && left < FEW_BITS && IN_CASE(state) && NEXT_TABLES(tails, 4) && object(ac, sizeof(*ac)))
	needs(!ALL_FEW(ac, state) || !FEW_FROM(tails, state + 1) || FEW_LESS(tails, state, left))
	writes(bytes(tails + (state << FEW_BITS), sizeof(*tails) * FEW_TABLE), seen_entry)
	gives(!ALL_FEW(ac, state) || !FEW_FROM(tails, state + 1) || FEW_LESS(tails, state, left + 1))
)
{
#ifdef STATE_NUMBER
	state = STATE_NUMBER;
#endif
	uint64_t *const here = tails + (state << FEW_BITS);
	few_codes(here + (1 << left), here + FEW_TABLE, ac, state, left);
}
`);
r("which is not needed later. Proof: z3 */", "which is not needed later. Proof: z3; cases STATE_NUMBER:4 */");
r("needs(state >= 0 && state < 4 && NEXT_TABLES(next, 4)", "needs(state >= 0 && state < 4 && IN_CASE(state) && NEXT_TABLES(next, 4)");
r("	needs(!ALL_FEW(ac) || FEW_FROM(tails, state + 1))\n	gives(!ALL_FEW(ac) || (FEW_FROM(tails, state) && FEW_NEXT_IS(next, state)))\n)\n{\n	uint64_t *const here = tails + (state << FEW_BITS), *const behind = here + FEW_TABLE;\n",
"	gives(!ALL_FEW(ac, state) || !FEW_FROM(tails, state + 1) || (FEW_LESS(tails, state, FEW_BITS) && FEW_NEXT_IS(next, state)))\n)\n{\n#ifdef STATE_NUMBER\n	state = STATE_NUMBER;\n#endif\n");
r("keeps(!ALL_FEW(ac) || (FEW_FROM(tails, state + 1) && FEW_LESS(tails, state, left)))", "keeps(!ALL_FEW(ac, state) || !FEW_FROM(tails, state + 1) || FEW_LESS(tails, state, left))");
r("		few_codes(here + (1 << left), behind, ac, state, left);\n	few_codes(next + (state << FEW_BITS), behind, ac, state, FEW_BITS);", "		few_shorter(tails, ac, state, left);\n	few_codes(next + (state << FEW_BITS), tails + ((state + 1) << FEW_BITS), ac, state, FEW_BITS);");
r(`				t[--at] = n << 8 | ac->symbols[k];
		}
	memset(t, 0, sizeof(*t) * at);`, `				t[--at] = n << 8 | ac->symbols[k];
		}
	for (int i = 0; i < at; i++)
	LOOP(
		writes(i, bytes(t, sizeof(*t) * FEW_TABLE))
		keeps(i >= 0 && i <= at)
		keeps(!any || (place >= i && place < at) || FEW_CODE_IS(t))
		lessens(at - i)
	)
		t[i] = 0;`);
r(`/* Proof: z3 */
STEP void
few_table(`, `#define EACH_FEW(c) (ALL_FEW(c, 0) && ALL_FEW(c, 1) && ALL_FEW(c, 2) && ALL_FEW(c, 3))
/* Proof: any-tables; z3 */
STEP void
few_table(`);
t = t.split("!ALL_FEW(ac) ||").join("!EACH_FEW(ac) ||");
writeFileSync(f, t);
