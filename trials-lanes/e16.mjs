import { readFileSync, writeFileSync } from "node:fs";
const f = "native/jpeg-steps.h"; let t = readFileSync(f, "utf8");
t = t.replaceAll("FOR_ENTRIES(i, out, n, ", "FILL_ENTRIES(i, out, n, ").replaceAll("FOR_FEW(i, out, n, ", "FILL_FEW(i, out, n, ");
const a = t.indexOf("/* A loop over them which writes 16 bytes at a time"), b = t.indexOf("#ifdef CBMC\n#include \"proofs/memory/lane-tables.h\""); if (a < 0 || b < a) throw 1;
t = t.slice(0, a) + `/* A loop over them which writes 16 bytes at a time, if there are as many */
#define FEW_ENTRIES(n) (ENTRIES(n) < 4)
#define FOR_ENTRIES(i, t, n) FILL_ENTRIES(i, t, n, 1)
/* The same if a promise is about one of them, which has this property as soon as it's written */
#define FILL_ENTRIES(i, t, n, ...) for (int i = 0; i < (int) ENTRIES(n); i += 4) LOOP( \\
	writes(i, NEW_ENTRIES(t, n)) \\
	keeps(i >= 0 && i <= (int) ENTRIES(n) && !(i & 3)) \\
	keeps(i <= (int) ENTRIES(seen_entry) || !SEEN(n) || (__VA_ARGS__)) \\
	lessens((int) ENTRIES(n) - i) \\
)
/* and one for up to two entries of a narrow table */
#define FILL_FEW(i, t, n, ...) for (int i = 0; i < n; i++) LOOP( \\
	writes(i, NEW_ENTRIES(t, n)) \\
	keeps(i >= 0 && i <= n) \\
	keeps(i <= seen_entry || !SEEN(n) || (__VA_ARGS__)) \\
	lessens(n - i) \\
)

` + t.slice(b); writeFileSync(f, t);
