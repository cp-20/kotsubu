import { readFileSync, writeFileSync } from "node:fs";
let f = "native/jpeg-steps.h", t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
t = t.replace(/(#define SOME_ENTRIES\(t, n\) \\\n	needs\()/, "$1ONE_WIDTH && ");
r("#define SEE_ENTRY(i) ((void) 0)\n#endif", "#define SEE_ENTRY(i) ((void) 0)\n#endif\n/* Some proofs are easier for one width of a table at a time. */\n#ifdef WIDE_TABLE\n#define ONE_WIDTH ((wide) == WIDE_TABLE)\n#define KNOW_WIDTH() (wide = WIDE_TABLE)\n#else\n#define ONE_WIDTH 1\n#define KNOW_WIDTH() ((void) 0)\n#endif");
r("{\n	const vec v = entry_of(values, e, wide);", "{\n	KNOW_WIDTH();\n	const vec v = entry_of(values, e, wide);"); r("{\n	const vec add = entry_of(values, first, wide);", "{\n	KNOW_WIDTH();\n	const vec add = entry_of(values, first, wide);");
r("{\n	const int run = symbol >> 4, size = symbol & 15, rest = left - n, used = n + size, passed = run + 1, whole = left == WINDOW;", "{\n	KNOW_WIDTH();\n	const int run = symbol >> 4, size = symbol & 15, rest = left - n, used = n + size, passed = run + 1, whole = left == WINDOW;");
t = t.replaceAll("Proof: values */\nINLINE void\nfill_steps", "Proof: values; cases WIDE_TABLE */\nINLINE void\nfill_steps").replaceAll("take only this step. Proof: values */", "take only this step.\n * Proof: values; cases WIDE_TABLE */").replaceAll(" * Proof: z3 */", " * Proof: z3; cases WIDE_TABLE */");
writeFileSync(f, t);
