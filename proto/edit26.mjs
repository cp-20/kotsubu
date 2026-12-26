import { readFileSync, writeFileSync } from "node:fs";
const path = "native/deflate-parts.c"; let t = readFileSync(path, "utf8");
const change = (a, b) => { if (t.split(a).length !== 2) throw new Error(`not once: ${a.slice(0, 90)}`); t = t.replace(a, () => b); };
change("/* Write what is between two places. `uses` has the numbers of all of that. */\nstatic int\nwrite_part(Block *b, const uint8_t *from, size_t n, const Mark *start, const Mark *end, const Uses *uses, int last)",
`/* What becomes a block */
typedef struct {
	Mark start, end;
	Uses uses;
	float bits;                    /* See bits_for(). */
} Part;

/* In promises: a part of what was found, and the numbers of everything in it */
#define PART(b, p) (MARKED(b, &(p)->start) && MARKED(b, &(p)->end) && (p)->start.sequence <= (p)->end.sequence && \\
	(p)->start.literal <= (p)->end.literal && USES_BETWEEN(b, &(p)->uses, (p)->start.sequence, (p)->end.sequence))
#define NEW_WRITTEN(b) (b)->first, (b)->first_literal, (b)->count, (b)->literal_count, (b)->run, \\
	(b)->uses, (b)->sampled, (b)->counted, (b)->listed, NEW_FILE(&(b)->bits)
/* What stays the same while parts are written */
#define BLOCK_AS(b, then) ((b)->count == then((b)->count) && (b)->literal_count == then((b)->literal_count) && (b)->run == then((b)->run) && \\
	(b)->first <= (b)->count && (b)->first_literal <= (b)->literal_count && (b)->listed <= (b)->count && (b)->counted <= (b)->literal_count)

static int
write_part(Block *b, const uint8_t *from, size_t n, const Part *p, int last)`);
const from = t.indexOf("PROMISE(\n", t.indexOf("write_part(Block *b")), body = t.indexOf("	const size_t count = b->count, literal_count", from), old = t.slice(from, body);
t = t.replace(old, () => `PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && (last == 0 || last == 1) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(p, sizeof(Part)) && PART(b, p))
	writes(p->start.sequence < b->count: b->list[p->start.sequence].literals)
	writes(NEW_WRITTEN(b))
	gives(BLOCK_AS(b, before))
	gives(!returned || FLUSHED(&b->bits))
)
{
	const Mark *const start = &p->start, *const end = &p->end;
`);
change("	b->uses = *uses;\n", "	b->uses = p->uses;\n");
const tail = t.indexOf("/* What stays the same while parts are written */", t.indexOf("	return good;"));
t = t.slice(0, tail) + `/* The next piece goes from the end of the part to \`further\`. If one block for both isn't
 * shorter, write the part, and begin another one. Returns 0 if there is no memory. */
static int
add_piece(Block *b, const uint8_t *from, size_t n, Part *p, const Uses *next, const Mark *further)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(p, sizeof(Part)) && object(next, sizeof(Uses)) && object(further, sizeof(Mark)) && PART(b, p) && MARKED(b, further))
	needs(p->end.sequence <= further->sequence && p->end.literal <= further->literal)
	needs(USES_BETWEEN(b, next, p->end.sequence, further->sequence))
	writes(*p, whole(b->list), NEW_WRITTEN(b))
	gives(BLOCK_AS(b, before) && SEQUENCES_RIGHT(b->list, b->count) && DISTANCES_STAY(b->list, b->count, before))
	gives(PART(b, p) && p->end.sequence == further->sequence && p->end.literal == further->literal)
	gives(!returned || BITS(&b->bits, PACKED / 2))
)
{
	const Uses none = { 0 };
	const float alone = bits_for(next, &none), joined = bits_for(&p->uses, next);
	if (joined <= p->bits + alone) {
		p->uses = sum_of_uses(&p->uses, next);
		p->bits = joined;
	}
	else {
		if (!write_part(b, from, n, p, 0))
			return 0;
		p->start = p->end;
		p->uses = *next;
		p->bits = alone;
	}
	p->end = *further;
	return 1;
}

int
write_parts(Block *b, const uint8_t *from, size_t n, int last)
{
	if (b->literal_count + b->count < 2 * PIECE)
		return write_block(b, from, n, last);
	Part part = { 0 };
	Mark further = { 0 };
	int more = 1;
	while (more)
	LOOP(
		writes(more, further, part, whole(b->list), NEW_WRITTEN(b))
		keeps((more == 0 || more == 1) && BITS(&b->bits, PACKED / 2) && MARKED(b, &further))
		keeps(BLOCK_AS(b, entered) && SEQUENCES_RIGHT(b->list, b->count))
		keeps(PART(b, &part) && part.end.sequence == further.sequence && part.end.literal == further.literal)
		lessens(b->count - further.sequence + b->literal_count - further.literal, more)
	) {
		Uses next;
		more = next_piece(b, &further, &next);
		if (!add_piece(b, from, n, &part, &next, &further))
			return 0;
	}
	return write_part(b, from, n, &part, last);
}
`;
writeFileSync(path, t);
