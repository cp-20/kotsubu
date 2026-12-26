import { readFileSync, writeFileSync } from "node:fs";
let f = "native/proofs/memory/lane-tables.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r("#define NOT_BOTH(symbol, more, shown, wide) (PASSED_BY(more, wide) + RUN_OF(symbol) + 1 > MOST_PASSED || ((wide) && ((shown) & NO_ROOM(RUN_OF(symbol) + 1))))", "#define NOT_BOTH(passed, more, shown, wide) (PASSED_BY(more, wide) + (passed) > MOST_PASSED || ((wide) && ((shown) & NO_ROOM(passed))))");
t = t.replaceAll("NOT_BOTH(symbol, more", "NOT_BOTH(RUN_OF(symbol) + 1, more");
r("#define SHOWN_BEHIND(shown, run) ((run) + 1 < SHOWN ? (shown) >> 8 * ((run) + 1 < SHOWN ? (run) + 1 : 0) : 0)", "#define SHOWN_BEHIND(shown, passed) ((passed) < SHOWN ? (shown) >> 8 * ((passed) < SHOWN ? (passed) : 0) : 0)");
r("SHOWN_BEHIND(shown, RUN_OF(symbol))", "SHOWN_BEHIND(shown, RUN_OF(symbol) + 1)");
t = t.trimEnd() + `

/* ---- For the functions that fill a table ---- */

#ifdef CBMC
extern uint64_t any_step[WINDOW + 1], any_shown[WINDOW + 1];
/* The entry that a function tells about, counted from the first one that it gets. Its caller says which one. */
static int seen_entry;
#define SEE_ENTRY(i) (seen_entry = (i))
#else
#define SEE_ENTRY(i) ((void) 0)
#endif
#define SEEN(n) (seen_entry >= 0 && seen_entry < (n))
/* An entry has this step and these values. */
#define ENTRY_IS(t, i, step, shown, wide) (STEP_IN(t, i, wide) == ((wide) ? (step) : (uint32_t) (step)) && (!(wide) || SHOWN_IN(t, i) == (shown)))
/* What a Most says about an entry */
#define MOST_HOLDS(most, step, shown, wide) (PASSED_BY(step, wide) <= (most).passed && (!(wide) || (most).reach >= SHOWN || !((shown) << 8 * ((most).reach < SHOWN ? (most).reach : 0))))
/* An entry behind a step which passes some coefficients */
#define COPY_IS(t, i, passed, values, first, more, shown, wide) (NOT_BOTH(passed, more, shown, wide) ? ENTRY_IS(t, i, first, values, wide) : \\
	ENTRY_IS(t, i, BOTH_STEPS(first, more), (values) + SHOWN_BEHIND(shown, passed), wide))
/* The values of these coefficients are in no other place. */
#define VALUES_FIT(values, passed) ((passed) >= SHOWN || !((values) << 8 * ((passed) < SHOWN ? (passed) : 0)))
`; writeFileSync(f, t);
f = "native/jpeg-steps.h"; t = readFileSync(f, "utf8");
r("#define FOR_ENTRIES(i, t, n) for (int i = 0; i < (int) ENTRIES(n); i += 4) \\\n	LOOP(writes(i, NEW_ENTRIES(t, n)) keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 3)) lessens((int) ENTRIES(n) - i))", "#define FOR_ENTRIES(i, t, n, ...) for (int i = 0; i < (int) ENTRIES(n); i += 4) \\\n	LOOP(writes(i, NEW_ENTRIES(t, n)) keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 3)) keeps(i <= (int) ENTRIES(seen_entry) || !SEEN(n) || (__VA_ARGS__)) lessens((int) ENTRIES(n) - i))");
r("#define FOR_FEW(i, t, n) for (int i = 0; i < n; i++) COUNTS(i, n, NEW_ENTRIES(t, n))", "#define FOR_FEW(i, t, n, ...) for (int i = 0; i < n; i++) \\\n	LOOP(writes(i, NEW_ENTRIES(t, n)) keeps(i >= 0 && i <= n) keeps(i <= seen_entry || !SEEN(n) || (__VA_ARGS__)) lessens(n - i))");
r("/* An entry, as often as it fits into 16 bytes */", "#ifdef CBMC\n#include \"proofs/memory/lane-tables.h\"\n#else\n#define SEE_ENTRY(i) ((void) 0)\n#endif\n\n/* An entry, as often as it fits into 16 bytes. Proof: values */");
r("PROMISE(SOME_ENTRIES(out, n) writes(NEW_ENTRIES(out, n)))\n{\n	const vec v", "PROMISE(SOME_ENTRIES(out, n) writes(NEW_ENTRIES(out, n)) gives(!SEEN(n) || ENTRY_IS(out, seen_entry, e, values, wide)))\n{\n	const vec v");
r("INLINE void\nfill_steps(", "/* Proof: values */\nINLINE void\nfill_steps(");
r("		FOR_FEW(i, out, n)\n			out[i] = e;", "		FOR_FEW(i, out, n, ENTRY_IS(out, seen_entry, e, values, wide))\n			out[i] = e;");
r("		FOR_ENTRIES(i, out, n)\n			wasm_v128_store(out + i, v);", "		FOR_ENTRIES(i, out, n, ENTRY_IS(out, seen_entry, e, values, wide))\n			wasm_v128_store(out + i, v);");
r("An entry, as often as it fits into 16 bytes. Proof: values */", "An entry, as often as it fits into 16 bytes */");
// copy_steps
r(" * coefficients that it passes. Where that gets too much, take only this step. */", " * coefficients that it passes. Where that gets too much, take only this step. Proof: values */");
r("needs(passed >= 0 && passed <= 16) writes(NEW_ENTRIES(out, n)))\n{\n	const vec add", `needs(passed >= 0 && passed <= 16) writes(NEW_ENTRIES(out, n))
	needs(wide ? VALUES_FIT(values, passed) : first <= ~0u)
	gives(!SEEN(n) || !MOST_HOLDS(most, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide) || COPIED))
{
	const vec add`);
r("INLINE void\ncopy_steps(", "#define COPIED COPY_IS(out, seen_entry, passed, values, first, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide)\nINLINE void\ncopy_steps(");
r("		COUNTS(i, n, NEW_ENTRIES(out, n))\n		{\n			const uint64_t e = step_of(from", "		LOOP(writes(i, NEW_ENTRIES(out, n)) keeps(i >= 0 && i <= n) keeps(i <= seen_entry || !SEEN(n) || COPIED) lessens(n - i))\n		{\n			const uint64_t e = step_of(from");
const holds = "!MOST_HOLDS(most, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide) || COPIED";
r("		FOR_FEW(i, out, n)\n			out[i] = first + from[i];", `		FOR_FEW(i, out, n, ${holds})\n			out[i] = first + from[i];`);
r("	else if (!wide)\n		FOR_ENTRIES(i, out, n)", `	else if (!wide)\n		FOR_ENTRIES(i, out, n, ${holds})`);
r("			FOR_ENTRIES(i, out, n)\n				wasm", `			FOR_ENTRIES(i, out, n, ${holds})\n				wasm`);
r("			FOR_ENTRIES(i, out, n)\n			{", `			FOR_ENTRIES(i, out, n, ${holds})\n			{`);
t = t.replaceAll(holds, "MOST_COPIED"); r("#define COPIED COPY_IS(", `#define MOST_COPIED (!MOST_HOLDS(most, STEP_IN(from, seen_entry, wide), SHOWN_IN(from, seen_entry), wide) || COPIED)\n#define COPIED COPY_IS(`); 
t = t.replaceAll("gives(!SEEN(n) || MOST_COPIED)", "gives(!SEEN(n) || MOST_COPIED)");
writeFileSync(f, t);
