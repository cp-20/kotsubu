import { readFileSync, writeFileSync } from "node:fs";
const f = "native/jpeg-steps.h"; let t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r("#define FOR_ENTRIES(i, t, n) FILL_ENTRIES(i, t, n, 1)\n/* The same if a promise is about one of them, which has this property as soon as it's written */\n", "");
r("/* A loop over them which writes 16 bytes at a time, if there are as many */\n", "/* A loop over them which writes 16 bytes at a time, if there are as many. A promise is about one\n * of them, which has this property as soon as it's written. */\n");
r("/* In promises: the entry for any_window is right, and `all`", `/* In promises: a loop over codes, whose entries begin at the end of a table.
 * \`at\` of them have no meaning yet. */
#define CODES_LOOP(n, k, at, bits, ...) LOOP( \\
	writes(n, k, at, __VA_ARGS__) \\
	keeps(n >= 1 && n <= (bits) + 1 && at >= 0 && at <= 1 << (bits)) \\
	lessens((bits) + 1 - n) \\
)
#define CODES_LOOP_INSIDE(i, k, at, count, bits, ...) LOOP( \\
	writes(i, k, at, __VA_ARGS__) \\
	keeps(i >= 0 && i <= (count) && at >= 0 && at <= 1 << (bits)) \\
	lessens((count) - i) \\
)

/* In promises: the entry for any_window is right, and \`all\``);
writeFileSync(f, t);
