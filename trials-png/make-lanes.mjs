// make-lanes.mjs OUT: the reader of the package with the lanes of lanes.h in read_codes(), as a prototype
import { readFileSync, writeFileSync } from "node:fs";
let t = readFileSync("native/zlib-reader.c", "utf8");
const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length + " " + a); t = t.replace(a, () => b); };
r("	owner = z;\n", "	owner = z;\n	lanes_for.ready = 0;\n");
r("/* The same with at least one symbol */\n", `#include "lanes.h"\n/* The same with at least one symbol */\n`);
r("	const size_t start = *done;\n	const int ok = start >= reach", "	const int from_lanes = lanes_go(z, part, limit, buffer, done, stop);\n	if (from_lanes >= 0)\n		return from_lanes;\n	const size_t start = *done;\n	const int ok = start >= reach");
r('/* The tables for the current block of one reader.', 'static struct { const void *of; int ready, works; } lanes_for;\n/* The tables for the current block of one reader.');
t = t.replaceAll('#include "', '#include "../native/').replace("../native/lanes.h", "lanes.h");
writeFileSync(process.argv[2], `${process.argv.slice(3).map(d => "#define " + d.replace("=", " ")).join("\n")}\n${t}`);
