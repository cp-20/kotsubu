#define FOLLOWS_LISTS
#include "deflate-parts.h"

/* About so many literals and matches are looked at together. */
enum { PIECE = 1024 };

/* How far the pieces are */
typedef struct {
	size_t literal, sequence;
	size_t taken;                  /* so many literals of this sequence, or of those behind the last one */
	size_t bytes;                  /* of the data */
} Mark;

/* n * log2(n) for each lane, within 1% */
INLINE vec
log_products(vec n)
{
	const vec one = wasm_f32x4_const_splat(1), x = wasm_f32x4_convert_i32x4(n);
	const vec power = wasm_f32x4_convert_i32x4(wasm_i32x4_sub(wasm_i32x4_shr(x, 23), wasm_i32x4_const_splat(127)));
	/* The number between 1 and 2 that is left, and a parabola for its logarithm */
	const vec rest = wasm_v128_or(wasm_v128_and(x, wasm_i32x4_const_splat(0x7fffff)), one);
	const vec part = wasm_f32x4_mul(wasm_f32x4_sub(rest, one), wasm_f32x4_sub(wasm_f32x4_const_splat(5 / 3.f), wasm_f32x4_mul(rest, wasm_f32x4_const_splat(1 / 3.f))));
	return wasm_f32x4_mul(x, wasm_f32x4_add(power, part));
}

INLINE float
sum_of_lanes(vec v)
{
	const vec pairs = wasm_f32x4_add(v, wasm_i32x4_shuffle(v, v, 2, 3, 0, 1));
	return wasm_f32x4_extract_lane(pairs, 0) + wasm_f32x4_extract_lane(pairs, 1);
}

/* About how many bits a block has for all of these together: the start with the codes, and
 * everything with the shortest code for its number of uses */
STEP float
bits_for(const Uses *a, const Uses *b)
PROMISE(needs(object(a, sizeof(Uses)) && object(b, sizeof(Uses))) writes())
{
	enum { SOME = sizeof(Uses) / 4, NEAR = 2 * LITERALS, START = 80 };
	const uint32_t *const p = (const uint32_t *) a, *const q = (const uint32_t *) b;
	const vec zero = wasm_i32x4_const_splat(0);
	vec bits = zero, kinds = zero, all[2] = { zero, zero };
	for (int i = 0; i < SOME; i += 4)
	LOOP(writes(i, bits, kinds, whole(all)) keeps(i >= 0 && i <= SOME && i % 4 == 0) lessens(SOME - i)) {
		const vec n = wasm_i32x4_add(wasm_v128_load(p + i), wasm_v128_load(q + i));
		bits = wasm_f32x4_add(bits, log_products(n));
		kinds = wasm_i32x4_sub(kinds, wasm_i32x4_ne(n, zero));
		all[i >= NEAR] = wasm_i32x4_add(all[i >= NEAR], n);
	}
	const vec sums = wasm_f32x4_make(sum_of_lanes(wasm_f32x4_convert_i32x4(all[0])), sum_of_lanes(wasm_f32x4_convert_i32x4(all[1])), 0, 0);
	return START + 4.25f * sum_of_lanes(wasm_f32x4_convert_i32x4(kinds)) + sum_of_lanes(log_products(wasm_i32x4_trunc_sat_f32x4(sums))) - sum_of_lanes(bits);
}

/* In promises: a place in what was found */
#define MARKED(b, m) ((m)->sequence <= (b)->count && (m)->literal <= (b)->literal_count)
/* Count any symbol, as in USES_KNOWN. When merging two ranges, the
 * distance of the selected sequence also needs the upper bound in the
 * other range, even when this sequence is outside that range. */
#define AT_SYMBOL(b, u) ((u)->distances[(b)->list[any_sequence].distance])
#define USES_BETWEEN(b, u, from, to) (whichever(any_sequence, (b)->count, AT_SYMBOL(b, u) <= (to) - (from) && \
	(any_sequence < (from) || any_sequence >= (to) || AT_SYMBOL(b, u))) && \
	whichever(any_symbol, DISTANCES + 2, (u)->distances[any_symbol] <= (to) - (from)))

#ifdef CBMC
/* One use of TILED at the current match. Proof: choose */
static void
cut_joins(const Block *b, size_t i, size_t finish)
PROMISE(
	needs(object(b, sizeof(Block)) && OPEN_BLOCK(b) && i < b->count && b->run <= finish)
	needs(TILED(b->list, b->count, finish - b->run, b->literal_count - b->run) && choose(any_sequence, i))
	writes()
	gives(HAS_PLACE(b->list[i]) && JOINS(b->list[i], NEXT_PLACE(b->list, i, b->count, finish - b->run),
		NEXT_LITERAL(b->list, i, b->count, b->literal_count - b->run)))
)
{
	(void) b, (void) i, (void) finish;
}

/* Any sequence ends no later than the beginning of the final run. */
static void
cut_fits(const Block *b, size_t i, size_t finish)
PROMISE(
	needs(object(b, sizeof(Block)) && OPEN_BLOCK(b) && i < b->count && b->run <= finish)
	needs(TILED(b->list, b->count, finish - b->run, b->literal_count - b->run))
	writes()
	gives(HAS_PLACE(b->list[i]) && JOINS(b->list[i], NEXT_PLACE(b->list, i, b->count, finish - b->run),
		NEXT_LITERAL(b->list, i, b->count, b->literal_count - b->run)))
	gives(COPY_END(b->list[i]) <= finish - b->run && b->list[i].literal + b->list[i].literals <= b->literal_count - b->run)
)
{
	cut_joins(b, i, finish);
	for (size_t j = i + 1; j < b->count; j++)
	LOOP(
		writes(j)
		keeps(j > i && j <= b->count)
		keeps(COPY_END(b->list[i]) <= (j < b->count ? b->list[j].place : finish - b->run))
		keeps(b->list[i].literal + b->list[i].literals <= (j < b->count ? b->list[j].literal : b->literal_count - b->run))
		lessens(b->count - j)
	)
		cut_joins(b, j, finish);
}
#endif

/* Count the next piece. Returns 0 if nothing is left behind it. */
static int
next_piece(const Block *b, Mark *p, Uses *u RECORD_BLOCK(size_t base, size_t finish))
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && object(p, sizeof(Mark)) && MARKED(b, p) && object(u, sizeof(Uses)))
	needs(CUT_LIST(b, base, finish) && CUT_AT(b, p))
	writes(*p, *u)
	gives(CUT_AT(b, p) && CUT_MOVES(p, before) && (returned || CUT_LAST(b, p)))
	gives(MARKED(b, p) && p->sequence >= before(p->sequence) && p->literal >= before(p->literal))
	gives(USES_BETWEEN(b, u, before(p->sequence), p->sequence))
	gives(returned == 0 || (returned == 1 && (p->sequence > before(p->sequence) || p->literal > before(p->literal))))
)
{
	*u = (Uses) { 0 };
	for (size_t some = 0; some < PIECE;)
	LOOP(
		writes(some, *p, *u)
		keeps(MARKED(b, p) && p->sequence >= entered(p->sequence) && p->literal >= entered(p->literal) && some <= 4 * PIECE)
		keeps(CUT_AT(b, p) && CUT_MOVES(p, entered))
		keeps(USES_BETWEEN(b, u, entered(p->sequence), p->sequence))
		keeps(some == 0 || p->sequence > entered(p->sequence) || p->literal > entered(p->literal))
		lessens(b->count - p->sequence + b->literal_count - p->literal)
	) {
		const int end = p->sequence == b->count;
		only_proof(if (!end) cut_fits(b, p->sequence, finish);)
		const size_t run = end ? b->run : b->list[p->sequence].literals, left = b->literal_count - p->literal;
		size_t literals = run > p->taken ? run - p->taken : 0;
		literals = literals < left ? literals : left;
		/* A long run doesn't have to stay together. */
		const int more = literals > 2 * PIECE;
		literals = more ? PIECE : literals;
		count_bytes(u->literals, b->literals + p->literal, literals, 1);
		p->literal += literals;
		p->bytes += literals;
		some += literals + 1;
		if (more) {
			p->taken += literals;
			continue;
		}
		if (end) {
			p->taken += literals;
			return 0;
		}
		const Sequence s = b->list[p->sequence++];
		u->lengths[s.length]++;
		u->distances[s.distance % (DISTANCES + 2)]++;
		p->bytes += s.length + SHORTEST;
		p->taken = 0;
	}
	return 1;
}

static Uses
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

/* What becomes a block */
typedef struct {
	Mark start, end;
	float bits;                    /* See bits_for(). */
} Part;

/* In promises: a part of what was found, and the numbers of everything in it */
#define PART(b, p, uses) (MARKED(b, &(p)->start) && MARKED(b, &(p)->end) && (p)->start.sequence <= (p)->end.sequence && \
	(p)->start.literal <= (p)->end.literal && USES_BETWEEN(b, uses, (p)->start.sequence, (p)->end.sequence))
#define NEW_WRITTEN(b) (b)->first, (b)->first_literal, (b)->count, (b)->literal_count, (b)->run, \
	(b)->uses, (b)->sampled, (b)->counted, (b)->listed, NEW_FILE(&(b)->bits)
/* What stays the same while parts are written */
#define BLOCK_AS(b, then) ((b)->count == then((b)->count) && (b)->literal_count == then((b)->literal_count) && (b)->run == then((b)->run) && \
	(b)->first <= (b)->count && (b)->first_literal <= (b)->literal_count && (b)->listed <= (b)->count && (b)->counted <= (b)->literal_count)

/* Write this part as a block. */
static int
write_part(Block *b, const uint8_t *from, size_t n, const Part *p, const Uses *uses, int last RECORD_BLOCK(size_t base, size_t finish, BlockCall *sent))
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && (last == 0 || last == 1) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(p, sizeof(Part)) && object(uses, sizeof(Uses)) && PART(b, p, uses))
	needs(CUT_SOURCE(b) && object(sent, sizeof(BlockCall)) && NEXT_CUT(b, p))
	writes(p->start.sequence < b->count: b->list[p->start.sequence].literals)
	writes(*sent, NEW_WRITTEN(b))
	gives(p->start.sequence >= b->count || b->list[p->start.sequence].literals == before(b->list[p->start.sequence].literals))
	gives(!returned || CUT_SENT(b, p))
	gives(BLOCK_AS(b, before))
	gives(!returned || FLUSHED(&b->bits))
)
{
	const Mark *const start = &p->start, *const end = &p->end;
	const size_t count = b->count, literal_count = b->literal_count, run = b->run;
	/* An earlier part has the first literals of this run. */
	if (start->sequence < count)
		b->list[start->sequence].literals -= start->taken;
	b->first = start->sequence;
	b->first_literal = start->literal;
	b->listed = b->count = end->sequence;
	b->counted = b->literal_count = end->literal;
	const size_t taken = start->sequence == end->sequence ? start->taken : 0, literals = end->literal - start->literal;
	const size_t rest = end->taken > taken ? end->taken - taken : 0;
	b->run = rest < literals ? rest : literals;
	b->uses = *uses;
	b->sampled = 0;
	const size_t at = start->bytes < n ? start->bytes : n, stop = end->bytes < n ? end->bytes : n;
	const int good = write_block(b, from ? from + at : NULL, stop > at ? stop - at : 0, last RECORD_BLOCK(sent));
	b->count = count;
	b->literal_count = literal_count;
	b->run = run;
	if (start->sequence < count)
		b->list[start->sequence].literals += start->taken;
	return good;
}

/* The next piece goes from the end of the part to `further`. If one block for both isn't
 * shorter, write the part, and begin another one. Returns 0 if there is no memory. */
static int
add_piece(Block *b, const uint8_t *from, size_t n, Part *p, Uses *uses, const Uses *next, const Mark *further
	RECORD_BLOCK(size_t base, size_t finish, BlockCall *sent))
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(p, sizeof(Part)) && object(uses, sizeof(Uses)) && object(next, sizeof(Uses)) && object(further, sizeof(Mark)))
	needs(PART(b, p, uses) && MARKED(b, further))
	needs(p->end.sequence <= further->sequence && p->end.literal <= further->literal)
	needs(USES_BETWEEN(b, next, p->end.sequence, further->sequence))
	needs(CUT_SOURCE(b) && object(sent, sizeof(BlockCall)) && NEXT_CUT(b, p))
	needs(CUT_AT(b, further) && CUT_AFTER(&p->end, further))
	writes(p->start.sequence < b->count: b->list[p->start.sequence].literals)
	writes(*sent, *p, *uses, NEW_WRITTEN(b))
	gives(CUT_LIST(b, base, finish))
	gives(!returned || (NEXT_CUT(b, p) && CUT_SAME(&p->end, further) && CUT_FOLLOWS(p)))
	gives(BLOCK_AS(b, before) && SEQUENCES_RIGHT(b->list, b->count))
	gives(!returned || (FLUSHED(&b->bits) && PART(b, p, uses) && p->end.sequence == further->sequence && p->end.literal == further->literal))
)
{
	const Uses none = { 0 };
	const float alone = bits_for(next, &none), joined = bits_for(uses, next);
	if (joined <= p->bits + alone) {
		*uses = sum_of_uses(uses, next);
		p->bits = joined;
	}
	else {
		if (!write_part(b, from, n, p, uses, 0 RECORD_BLOCK(base, finish, sent)))
			return 0;
		p->start = p->end;
		*uses = *next;
		p->bits = alone;
	}
	p->end = *further;
	return 1;
}

/* Proof: z3; separate */
int
write_parts(Block *b, const uint8_t *from, size_t n, int last RECORD_BLOCK(size_t base, size_t finish, BlockCall *sent))
{
	only_proof(
		*sent = (BlockCall) { 0 };
		if (b->count)
			cut_fits(b, 0, finish);
		__CPROVER_assert(base <= finish, "the first match begins no later than the end of the block");
	)
	if (b->literal_count + b->count < 2 * PIECE)
		return write_block(b, from, n, last RECORD_BLOCK(sent));
	Part part = { 0 };
	Uses uses = { 0 };
	Mark further = { 0 };
	int more = 1;
	while (more)
	LOOP(
		writes(*sent, more, further, part, uses, whole(b->list), NEW_WRITTEN(b))
		keeps(CUT_SOURCE(b) && NEXT_CUT(b, &part) && CUT_SAME(&part.end, &further))
		keeps(more || CUT_LAST(b, &further))
		keeps((more == 0 || more == 1) && FLUSHED(&b->bits) && MARKED(b, &further))
		keeps(BLOCK_AS(b, entered) && SEQUENCES_RIGHT(b->list, b->count))
		keeps(PART(b, &part, &uses) && part.end.sequence == further.sequence && part.end.literal == further.literal)
		lessens(b->count - further.sequence, b->literal_count - further.literal, more)
	) {
		Uses next;
		more = next_piece(b, &further, &next RECORD_BLOCK(base, finish));
		if (!add_piece(b, from, n, &part, &uses, &next, &further RECORD_BLOCK(base, finish, sent)))
			return 0;
	}
	return write_part(b, from, n, &part, &uses, last RECORD_BLOCK(base, finish, sent));
}
