// make-chase.mjs OUT NAME=VALUE...: the reader of the package with chase.h in read_codes()
import { readFileSync, writeFileSync } from "node:fs";
let t = readFileSync("native/zlib-reader.c", "utf8");
const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length + " " + a); t = t.replace(a, () => b); };
r("static uint64_t tokens[(1 << TOKEN_BITS) + 2]", "static uint64_t tokens[(3 << TOKEN_BITS) + 2]");
r("END = 1 << 8, LONG = 2 << 8, KINDS = 3 << 8 };", "};\n#define END (1ull << 40)\n#define LONG (2ull << 40)\n#define KINDS (3ull << 40)");
r("tokens[code & mask] = RARE | bits | (litlen_symbol[i] == LITERALS ? END : 0);", "tokens[code & mask] = RARE | WORDS | (litlen_symbol[i] == LITERALS ? END | (uint64_t) bits << 42 : 0);");
r("token(RARE, bits, extra, least, 0);", "token(RARE | WORDS | 1 << (TOKEN_BITS + 3), bits, extra, least, 0);");
// A length alone is the only rare token with extra bits or a value
r("const int over = how == AT_END && out < end;\n	if (over)\n		DROP(entry & 63);", "const int over = how == AT_END && out < end;\n	if (over)\n		DROP(entry >> 48 ? entry >> 48 : entry >> 42 & 15);");
r("				entry = TOKEN_BITS + (symbol & 63);", "				entry = (uint64_t) (TOKEN_BITS + (symbol & 63)) << 48;");
r("	owner = z;\n", "	owner = z;\n	chase_for.ready = 0;\n");
r("/* The same with at least one symbol */\n", `#include "chase.h"\n/* The same with at least one symbol */\n`);
r("	const size_t start = *done;\n	const int ok = start >= reach", "	const int chased = chase(z, part, limit, buffer, done, stop);\n	if (chased >= 0)\n		return chased;\n	const size_t start = *done;\n	const int ok = start >= reach");
r('/* The tables for the current block of one reader.', 'static struct { const void *of; int ready, works; } chase_for;\n/* The tables for the current block of one reader.');
t = t.replaceAll('#include "', '#include "../native/').replace("../native/chase.h", "chase.h");
writeFileSync(process.argv[2], `${process.argv.slice(3).map(d => "#define " + d.replace("=", " ")).join("\n")}\n${t}`);
