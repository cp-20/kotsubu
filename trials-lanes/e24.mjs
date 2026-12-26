import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/jpeg-steps.h");
r("behind those for less. Proof: z3; separate; cases WIDE_TABLE BITS_LESS_ONE:11 */", "behind those for less. Proof: any-tables; z3; separate; cases WIDE_TABLE BITS_LESS_ONE:11 */");
r("	code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);", "	SAYS_STEP_KNOWN(ac, left, wide);\n	code_steps(tails + ENTRIES(1 << left), tails, most, ac, left, wide);");
r("/* The table for a whole window. Proof: z3;", "/* The table for a whole window. Proof: any-tables; z3;");
r("	code_steps(out, tails, most, ac, WINDOW, wide);", "	SAYS_STEP_KNOWN(ac, WINDOW, wide);\n	code_steps(out, tails, most, ac, WINDOW, wide);");
r("#define SAYS_FIRST_CODE(...) ((void) 0)\n", "#define SAYS_FIRST_CODE(...) ((void) 0)\n#define SAYS_STEP_KNOWN(...) ((void) 0)\n");
writeFileSync(f, t);
open("native/proofs/memory/lane-tables.h");
r("#define SAYS_FIRST_CODE(...) says_first_code(__VA_ARGS__)\n", "#define SAYS_FIRST_CODE(...) says_first_code(__VA_ARGS__)\n#define SAYS_STEP_KNOWN(...) says_step_known(__VA_ARGS__)\n");
r(`#define ALL_KNOWN __CPROVER_uninterpreted_all_known
`, `#define ALL_KNOWN __CPROVER_uninterpreted_all_known
_Bool __CPROVER_uninterpreted_any_step_is(int r, const Codes *c, int wide);
#undef ANY_STEP_IS
#define ANY_STEP_IS __CPROVER_uninterpreted_any_step_is
`);
r(`/* The start of a block */
#define FIRST_CODE_IS`, `#ifdef CBMC
/* What is known for each number of bits is known for this one. Proof: z3; cases WIDE_TABLE BITS_LESS_ONE:12 */
static void
says_step_known(const Codes *c, int left, int wide)
PROMISE(
	needs(object(c, sizeof(*c)) && left >= 1 && left <= WINDOW && IN_CASE(left) && ((wide) == 0 || (wide) == 1) && ONE_WIDTH)
	writes()
	gives(!ALL_KNOWN(c, wide) || (CODES_READY(c) && IS_WINDOW(any_window) && NOTHING_LEFT && ANY_STEP_IS(left, c, wide)))
	gives(!ALL_KNOWN(c, wide) || (ANY_BEHIND(left, wide) >= 0 && ANY_BEHIND(left, wide) < left))
)
{
	KNOW_WIDTH();
#ifdef BITS_LESS_ONE
	left = BITS_LESS_ONE + 1;
#endif
	(void) c;
	(void) left;
	(void) wide;
}
#endif

/* The start of a block */
#define FIRST_CODE_IS`);
writeFileSync(f, t);
open("native/jpeg-steps.h");
// The width has to be known before the proofs' header is read.
{ const a = t.indexOf("/* Some proofs are easier for one width of a table at a time. */"), e = "#define KNOW_WIDTH() ((void) 0)\n#endif\n", b = t.indexOf(e) + e.length; const part = t.slice(a, b); t = t.slice(0, a) + t.slice(b); r('#ifdef CBMC\n#include "proofs/memory/lane-tables.h"', part + '\n#ifdef CBMC\n#include "proofs/memory/lane-tables.h"'); }
writeFileSync(f, t);
