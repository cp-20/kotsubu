import { readFileSync, writeFileSync } from "node:fs";
const f = "native/proofs/memory/lane-tables.h"; let t = readFileSync(f, "utf8"); const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
r("static int seen_entry;\n#define SEE_ENTRY(i) (seen_entry = (i))\n", "static int seen_entry;\nstatic void\nsee_entry(int i)\nPROMISE(writes(seen_entry) gives(seen_entry == i))\n{\n	seen_entry = i;\n}\n#define SEE_ENTRY(i) see_entry(i)\n"); writeFileSync(f, t);
