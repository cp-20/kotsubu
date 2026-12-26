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
/* The distances of these sequences, and no others, were counted. */
#define USES_BETWEEN(b, u, from, to) (whichever(any_sequence, (b)->count, any_sequence < (from) || any_sequence >= (to) || \
	(u)->distances[(b)->list[any_sequence].distance]) && every(symbol_, DISTANCES + 2, (u)->distances[symbol_] <= (to) - (from)))

/* Count the next piece. Returns 0 if nothing is left behind it. */
static int
next_piece(const Block *b, Mark *p, Uses *u)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && object(p, sizeof(Mark)) && MARKED(b, p) && object(u, sizeof(Uses)))
	writes(*p, *u)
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
		keeps(USES_BETWEEN(b, u, entered(p->sequence), p->sequence))
		keeps(some == 0 || p->sequence > entered(p->sequence) || p->literal > entered(p->literal))
		lessens(b->count - p->sequence + b->literal_count - p->literal)
	) {
		const int end = p->sequence == b->count;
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

/* Write what is between two places. `uses` has the numbers of all of that. */
static int
write_part(Block *b, const uint8_t *from, size_t n, const Mark *start, const Mark *end, const Uses *uses, int last)
PROMISE(
	needs(object(b, sizeof(Block)) && BLOCK(b) && (last == 0 || last == 1) && n <= 1 << 28)
	needs(BITS(&b->bits, PACKED / 2) && object(b->bits.to, sizeof(Output)))
	needs(from == NULL || object(from, n))
	needs(object(start, sizeof(Mark)) && object(end, sizeof(Mark)) && object(uses, sizeof(Uses)) && MARKED(b, start) && MARKED(b, end))
	needs(start->sequence <= end->sequence && start->literal <= end->literal && USES_BETWEEN(b, uses, start->sequence, end->sequence))
	writes(start->sequence < b->count: b->list[start->sequence].literals)
	writes(b->first, b->first_literal, b->count, b->literal_count, b->run)
	writes(b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))
	gives(b->count == before(b->count) && b->literal_count == before(b->literal_count) && b->run == before(b->run))
	gives(b->first <= b->count && b->first_literal <= b->literal_count && b->listed <= b->count && b->counted <= b->literal_count)
	gives(!returned || FLUSHED(&b->bits))
)
{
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
	const int good = write_block(b, from ? from + at : NULL, stop > at ? stop - at : 0, last);
	b->count = count;
	b->literal_count = literal_count;
	b->run = run;
	if (start->sequence < count)
		b->list[start->sequence].literals += start->taken;
	return good;
}

/* What stays the same while parts are written */
#define BLOCK_AS(b, then) ((b)->count == then((b)->count) && (b)->literal_count == then((b)->literal_count) && (b)->run == then((b)->run) && \
	(b)->first <= (b)->count && (b)->first_literal <= (b)->literal_count && (b)->listed <= (b)->count && (b)->counted <= (b)->literal_count)

/* Proof: separate */
int
write_parts(Block *b, const uint8_t *from, size_t n, int last)
{
	if (b->literal_count + b->count < 2 * PIECE)
		return write_block(b, from, n, last);
	const Uses none = { 0 };
	Uses here, next;
	Mark start = { 0 }, further = start;
	int more = next_piece(b, &further, &here);
	Mark end = further;
	float bits = bits_for(&here, &none);
	while (more)
	LOOP(
		writes(more, further, end, start, here, next, bits, whole(b->list), b->first, b->first_literal, b->count, b->literal_count, b->run,
			b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))
		keeps(more == 0 || more == 1)
		keeps(BLOCK_AS(b, entered) && MARKED(b, &further) && MARKED(b, &end) && MARKED(b, &start) && FLUSHED(&b->bits))
		keeps(SEQUENCES_RIGHT(b->list, b->count) && USES_BETWEEN(b, &here, start.sequence, end.sequence))
		keeps(start.sequence <= end.sequence && start.literal <= end.literal && end.sequence == further.sequence && end.literal == further.literal)
		lessens(b->count - further.sequence + b->literal_count - further.literal, more)
	) {
		more = next_piece(b, &further, &next);
		const float alone = bits_for(&next, &none), joined = bits_for(&here, &next);
		if (joined <= bits + alone) {
			here = sum_of_uses(&here, &next);
			bits = joined;
		}
		else {
			if (!write_part(b, from, n, &start, &end, &here, 0))
				return 0;
			start = end;
			here = next;
			bits = alone;
		}
		end = further;
	}
	return write_part(b, from, n, &start, &end, &here, last);
}
