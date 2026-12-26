import { readFileSync, writeFileSync } from "node:fs";
const change = (path, list) => { let t = readFileSync(path, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(`${path}: not once: ${a.slice(0, 90)}`); t = t.replace(a, () => b); } writeFileSync(path, t); };
change("native/deflate-blocks.c", [
    ["needs the exact count as well. Its prefix sums start at zero and\n * each step uses the original list, including the distance symbol.", "needs the exact count as well. Its prefix sums start with the first\n * literal and each step uses the original list, including the distance symbol."],
    [`#define RUN_PREFIX(b, r, n) ((r)->sum[0] == 0 && (r)->sum[n] <= (n) * LITERAL_ROOM && \\
	(r)->bad <= (b)->count && ((r)->bad == (b)->count || ((r)->bad < (n) && (b)->list[(r)->bad].distance >= DISTANCES)) && \\
	whichever(writer_input, n, (r)->sum[writer_input] <= writer_input * LITERAL_ROOM && \\`,
    `#define RUN_PREFIX(b, r, n) ((r)->sum[(b)->first] == (b)->first_literal && (r)->sum[n] <= ((n) + 1) * LITERAL_ROOM && \\
	(r)->bad <= (b)->count && ((r)->bad == (b)->count || ((r)->bad < (n) && (b)->list[(r)->bad].distance >= DISTANCES)) && \\
	whichever(writer_input, n, writer_input < (b)->first || ((r)->sum[writer_input] <= (writer_input + 1) * LITERAL_ROOM && \\`],
    ["		((r)->bad < (b)->count || (b)->list[writer_input].distance < DISTANCES)))", "		((r)->bad < (b)->count || (b)->list[writer_input].distance < DISTANCES))))"],
    ["	r->bad = b->count;\n	r->sum[0] = 0;\n	for (size_t i = 0; i < b->count; i++)\n	LOOP(\n		writes(i, *r)\n		keeps(i <= b->count &&",
        "	r->bad = b->count;\n	r->sum[b->first] = b->first_literal;\n	for (size_t i = b->first; i < b->count; i++)\n	LOOP(\n		writes(i, *r)\n		keeps(i >= b->first && i <= b->count &&"],
]);
