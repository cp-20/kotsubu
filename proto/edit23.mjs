import { readFileSync, writeFileSync } from "node:fs";
const resolve = (path, sides) => {
    let i = 0, t = readFileSync(path, "utf8").replace(/<<<<<<< HEAD\n([\s\S]*?)=======\n([\s\S]*?)>>>>>>> [^\n]*\n/g, (_, a, b) => sides[i++](a, b));
    if (i !== sides.length) throw new Error(`${path}: ${i} conflicts`);
    writeFileSync(path, t);
};
const change = (path, list) => { let t = readFileSync(path, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(`${path}: not once: ${a.slice(0, 90)}`); t = t.replace(a, () => b); } writeFileSync(path, t); };

resolve("native/deflate-blocks.h", [
    () => `	(b)->first_literal <= (b)->literal_count && (b)->first <= (b)->count && (b)->run <= (b)->literal_count && \\
	(b)->counted <= (b)->literal_count && (b)->listed <= (b)->count && SEQUENCES_RIGHT((b)->list, (b)->count))
/* Each distance is one of the format. */
#define SEQUENCES_RIGHT(list, n) whichever(any_sequence, n, SEQUENCE_RIGHT((list)[any_sequence]))
/* The same with what is known about the numbers of uses: the symbols of the first distances were
 * counted. So their numbers can't be 0, and none is larger than n. */
#define COUNTED_BLOCK(b) (BLOCK(b) && USES_KNOWN(b, (b)->listed))
#define USES_KNOWN(b, n) (whichever(any_sequence, (b)->count, any_sequence < (b)->first || any_sequence >= (n) || \\
	(b)->uses.distances[(b)->list[any_sequence].distance]) && \\
	whichever(any_symbol, DISTANCES + 2, (b)->uses.distances[any_symbol] <= (n)))
`,
    () => `	writes(b->literal_count, b->count, b->run, b->first_literal, b->first, b->counted, b->listed, b->sampled, b->uses)
	gives(b->literal_count == 0 && b->count == 0 && b->run == 0 && b->first_literal == 0 && b->first == 0 && b->counted == 0 && b->listed == 0)
	gives(USES_KNOWN(b, 0))
`]);
resolve("native/deflate.h", [
    () => `#define WRITER(d) (COUNTED_BLOCK(&(d)->block) && FROM_START(d) && BITS(&(d)->block.bits, PACKED / 2) && object((d)->block.bits.to, sizeof(Output)))
/* Only write_parts() begins to write somewhere else. */
#define FROM_START(d) ((d)->block.first == 0 && (d)->block.first_literal == 0)
`,
    () => `	(d)->block.listed <= (d)->block.count && FROM_START(d) && FLUSHED(&(d)->block.bits) && \\
	SEQUENCES_RIGHT((d)->block.list, (d)->block.count) && USES_KNOWN(&(d)->block, (d)->block.listed))

#define NOTHING_YET(d) ((d)->at == BEGIN && (d)->block.literal_count == 0 && (d)->block.count == 0 && (d)->block.run == 0)
`]);
resolve("native/deflate.c", [
    () => `#include "deflate-parts.h"
#include "deflate-paths.h"
#include "proofs/memory/finish.h"
`,
    (a, b) => b,
    () => `	writes(d->block.literal_count, d->block.count, d->block.run, d->block.first, d->block.first_literal, whole(d->block.list))
	writes(d->block.uses, d->block.sampled, d->block.counted, d->block.listed, d->before, d->repeated, d->block_at, NEW_FILE(&d->block.bits))
	gives(!returned || (FLUSHED(&d->block.bits) && (last || (PLACED(d) && FITS(d) && !d->repeated && d->block.count == 0 && d->block.literal_count == 0))))
`,
    () => `	needs(FROM_START(d) && BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)) && USES_KNOWN(&d->block, d->block.listed))
`]);
change("native/deflate.c", [
    ["gains[along - 1] - distances[highest_bit(unit - 1)] };", "gains[along - 1] - cost_of(distances, unit) };"],
    ["if (above && gains[above - 1] - distances[highest_bit(up - 1)] > best.gain)\n		best = (Match) { above, up, gains[above - 1] - distances[highest_bit(up - 1)] };",
        "if (above && gains[above - 1] - cost_of(distances, up) > best.gain)\n		best = (Match) { above, up, gains[above - 1] - cost_of(distances, up) };"],
    ["/* Proof: any-loads */\nint\ndeflate_small(", "/* Proof: any-loads z3 */\nint\ndeflate_small("],
    ["			b->count = add_match(b->list, b->count, b->run, s.length + SHORTEST, s.distance);",
        "			/* find_path() has no larger distances, but it doesn't promise that. */\n			b->count = add_match(b->list, b->count, b->run, s.length + SHORTEST, (s.distance - 1) % HISTORY + 1);"],
]);
change("native/deflate-blocks.c", [
    ["#define MATCHES_RIGHT(b, c) whichever(any_sequence, (b)->count, MATCH_RIGHT((b)->list[any_sequence], c))",
        "#define MATCHES_RIGHT(b, c) whichever(any_sequence, (b)->count, any_sequence < (b)->first || MATCH_RIGHT((b)->list[any_sequence], c))"],
    ["	needs(i < b->count && b->count <= SEQUENCES + MORE_SEQUENCES && MATCHES_RIGHT(b, c)", "	needs(i >= b->first && i < b->count && b->count <= SEQUENCES + MORE_SEQUENCES && MATCHES_RIGHT(b, c)"],
    ["	needs(p->literal <= b->literal_count && p->run <= b->literal_count - p->literal && p->sequence <= b->count)\n	writes(*p, NEW_BITS",
        "	needs(p->literal <= b->literal_count && p->run <= b->literal_count - p->literal && p->sequence >= b->first && p->sequence <= b->count)\n	writes(*p, NEW_BITS"],
    ["/* The distance of each sequence has a code. */\n#define DISTANCES_CODED(b, lengths) whichever(any_sequence, (b)->count, (lengths)",
        "/* The distance of each sequence that will be written has a code. */\n#define DISTANCES_CODED(b, lengths) whichever(any_sequence, (b)->count, any_sequence < (b)->first || (lengths)"],
    ["	gives(whichever(any_sequence, b->count, GAP_RIGHT(", "	gives(whichever(any_sequence, b->count, any_sequence < b->first || GAP_RIGHT("],
]);
const parts = "native/deflate-parts.c";
change(parts, [
    ["#define MARKED(b, m) ((m)->sequence <= (b)->count && (m)->literal <= (b)->literal_count)\n",
        `#define MARKED(b, m) ((m)->sequence <= (b)->count && (m)->literal <= (b)->literal_count)
/* The distances of these sequences, and no others, were counted. */
#define USES_BETWEEN(b, u, from, to) (whichever(any_sequence, (b)->count, any_sequence < (from) || any_sequence >= (to) || \\
	(u)->distances[(b)->list[any_sequence].distance]) && every(symbol_, DISTANCES + 2, (u)->distances[symbol_] <= (to) - (from)))
`],
    ["	gives(returned == 0 || (returned == 1 && (p->sequence", "	gives(USES_BETWEEN(b, u, before(p->sequence), p->sequence))\n	gives(returned == 0 || (returned == 1 && (p->sequence"],
    ["		keeps(some == 0 || p->sequence > entered(p->sequence)", "		keeps(USES_BETWEEN(b, u, entered(p->sequence), p->sequence))\n		keeps(some == 0 || p->sequence > entered(p->sequence)"],
    [`static void
add_uses(Uses *to, const Uses *more)
PROMISE(needs(object(to, sizeof(Uses)) && object(more, sizeof(Uses))) writes(*to))
{
	enum { SOME = sizeof(Uses) / 4 };
	uint32_t *const p = (uint32_t *) to;
	const uint32_t *const q = (const uint32_t *) more;
	for (int i = 0; i < SOME; i++) COUNTS(i, SOME, *to)
		p[i] += q[i];
}
`, `static Uses
sum_of_uses(const Uses *a, const Uses *b)
PROMISE(
	needs(object(a, sizeof(Uses)) && object(b, sizeof(Uses)))
	writes()
	gives(every(i_, DISTANCES + 2, returned.distances[i_] == a->distances[i_] + b->distances[i_]))
)
{
	Uses sum;
	for (int i = 0; i < LITERALS; i++) COUNTS(i, LITERALS, sum) {
		sum.literals[i] = a->literals[i] + b->literals[i];
		sum.lengths[i] = a->lengths[i] + b->lengths[i];
	}
	for (int i = 0; i < DISTANCES + 2; i++)
	LOOP(
		writes(i, bytes(sum.distances, sizeof(sum.distances)))
		keeps(i >= 0 && i <= DISTANCES + 2 && every(i_, DISTANCES + 2, i_ >= i || sum.distances[i_] == a->distances[i_] + b->distances[i_]))
		lessens(DISTANCES + 2 - i)
	)
		sum.distances[i] = a->distances[i] + b->distances[i];
	return sum;
}
`],
    ["	needs(start->sequence <= end->sequence && start->literal <= end->literal)\n	writes(whole(b->list), b->first,", "	needs(start->sequence <= end->sequence && start->literal <= end->literal && USES_BETWEEN(b, uses, start->sequence, end->sequence))\n	writes(start->sequence < b->count: b->list[start->sequence].literals)\n	writes(b->first,"],
    ["		keeps(start.sequence <= end.sequence && start.literal", "		keeps(SEQUENCES_RIGHT(b->list, b->count) && USES_BETWEEN(b, &here, start.sequence, end.sequence))\n		keeps(start.sequence <= end.sequence && start.literal"],
    ["			add_uses(&here, &next);", "			here = sum_of_uses(&here, &next);"],
]);
change("native/deflate-parts.h", [["needs(object(b, sizeof(Block)) && BLOCK(b) && b->first", "needs(object(b, sizeof(Block)) && COUNTED_BLOCK(b) && b->first"]]);
