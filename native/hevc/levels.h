/* Reads the levels of a transform: ITU-T H.265, section 7.3.8.11. Most bins of a
 * picture are read here, so the state of their decoder stays in local variables. */

/* What is the same for all squares of a block */
typedef struct {
	/* The states for the question whether a level isn't 0: for the first square, for its
	 * first level, and for all others */
	uint8_t *first, *start, *others;
	const uint8_t *places, *order;
	/* The rows of hevc_level_states */
	const uint8_t (*rows)[16];
	int color, hides;
	/* Section 9.3.4.2.6: how large the levels of the squares before were, or 0 */
	uint8_t *adapted;
	int aligns;
} Reading;

/* The first bins of the place of the last level */
INLINE int
last_prefix(Bins *b, const uint8_t *bytes, uint8_t *states, int size, int plane)
{
	const int most = 2 * size - 1, shift = plane ? size - 2 : (size + 1) >> 2;
	states += plane ? 15 : 3 * (size - 2) + ((size - 1) >> 2);
	int n = 0;
	while (n < most && decide_and_keep(b, bytes, states + (n >> shift)))
		n++;
	return n;
}

INLINE int
last_place(Bins *b, const uint8_t *bytes, int prefix)
{
	if (prefix < 4)
		return prefix;
	const int n = (prefix >> 1) - 1;
	return ((2 + (prefix & 1)) << n) + equal_bins(b, bytes, n);
}

/* Which levels from number n down to 1 aren't 0. These bins are added to `found`. */
INLINE uint32_t
read_found(Bins *b, const uint8_t *bytes, uint8_t *states, const uint8_t *row, int n, uint32_t found)
{
	while (n > 0) {
		uint8_t *const state = states + row[n];
		const uint32_t next = decide(b, bytes, *state);
		found = 2 * found + (next & 1);
		n--;
		*state = next;
	}
	return found;
}

/* The same for n levels with one state */
INLINE uint32_t
read_run(Bins *b, const uint8_t *bytes, uint8_t *state, int n, uint32_t found)
{
	uint32_t next = *state;
	do {
		next = decide(b, bytes, next & 255);
		found = 2 * found + (next & 1);
	} while (--n > 0);
	*state = next;
	return found;
}

/* Section 9.3.3.11 for long numbers */
STEP int
read_long(Lane *l, int rice)
{
	const int prefix = count_ones(l, 32);
	if (prefix < 4)
		return (prefix << rice) + (rice ? equal(l, rice) : 0);
	if (prefix > 18)
		return 0;
	int bits = prefix - 3 + rice;
	uint64_t value = 0;
	for (; bits > 16; bits -= 16)
		value = value << 16 | equal(l, 16);
	value = (value << bits | equal(l, bits)) + (((1ull << (prefix - 3)) + 3 - 1) << rice);
	/* No level is that large. */
	return value < 1 << 24 ? value : 1 << 24;
}

INLINE int
to_level(int value)
{
	return value > 32767 ? 32767 : value < -32768 ? -32768 : value;
}

/* A byte for each of 16 bits, with all bits set or none */
INLINE vec
spread_bits(uint32_t bits)
{
	const vec v = wasm_i16x8_splat(bits), each = KEPT8(1, 2, 4, 8, 16, 32, 64, -128, 1, 2, 4, 8, 16, 32, 64, -128);
	return wasm_i8x16_eq(wasm_v128_and(wasm_i8x16_shuffle(v, v, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1), each), each);
}

/* Writes the levels of a square, which are 1, 2 or 3 before more is added. A bit of `signs` is only there for each level that
 * isn't 0, and all other numbers have one for each place. */
INLINE void
write_levels(const Reading *r, uint32_t found, uint32_t above, uint32_t two, uint32_t signs, int16_t *levels)
{
	/* The number of each level among those that aren't 0 */
	vec rank = wasm_v128_load64_zero(hevc_ranks[found & 255]);
	rank = wasm_i8x16_add(wasm_v128_load64_lane(hevc_ranks[found >> 8], rank, 1), wasm_i64x2_make(0, 0x0101010101010101ll * __builtin_popcount(found & 255)));
	const vec minus = wasm_i8x16_swizzle(spread_bits(signs), rank);
	const vec size = wasm_i8x16_add(wasm_i8x16_add(spread_bits(found), spread_bits(above)), spread_bits(two));
	/* The sizes are negative. */
	const vec level = wasm_i8x16_swizzle(wasm_i8x16_sub(wasm_v128_xor(size, wasm_v128_not(minus)), wasm_v128_not(minus)), wasm_v128_load(r->order));
	wasm_v128_store(levels, wasm_i16x8_extend_low_i8x16(level));
	wasm_v128_store(levels + 8, wasm_i16x8_extend_high_i8x16(level));
}

/* Reads the sizes and signs of the levels of a square. `found` tells which ones aren't
 * 0. Returns a number with all bits of the sizes that aren't below 4. */
INLINE int
read_sizes(Lane *l, Bins *b, const Reading *r, uint32_t found, uint8_t *above_1, uint8_t *above_2, int *any_above, int16_t *levels)
{
	/* Which ones are above 1 and 2? Only the first ones have such a bin. The highest bit belongs to the first one, as in
	 * `found`. */
	const uint8_t *const bytes = l->bytes;
	const int count = __builtin_popcount(found);
	uint32_t above = 0, state = 1, left = found;
	for (int j = 0; j < 8 && left; j++) {
		const uint32_t next = decide(b, bytes, above_1[state]), bit = 1u << (31 - __builtin_clz(left));
		above_1[state] = next;
		left ^= bit;
		above |= bit & -(next & 1);
		/* 0 after the first one, otherwise 2, 3, 3 and so on */
		state = above ? 0 : j ? 3 : 2;
	}
	*any_above = above > 0;
	/* Which levels have more bins, because these ones weren't enough: also all without such a bin */
	uint32_t more = left, two = 0;
	if (above) {
		const uint32_t first = 1u << (31 - __builtin_clz(above));
		more |= above;
		if (decide_and_keep(b, bytes, above_2))
			two = first;
		else
			more ^= first;
	}

	/* Signs, except for one that follows from the sum of the levels */
	const int hidden = r->hides && 31 - __builtin_clz(found) - __builtin_ctz(found) > 3;
	if (r->aligns && more)
		align_bins(b);
	uint32_t ahead = look_ahead(b, bytes), rest = ahead << (32 - AHEAD);
	int used = count - hidden;
	uint32_t signs = ~rest >> (32 - used) << hidden;
	rest <<= used;

	write_levels(r, found, above, two, signs, levels);
	int all = 0;
	uint32_t sum = 0;
	if (more) {
		int rice = r->adapted ? *r->adapted >> 2 : 0, begun = !r->adapted;
		const int most = r->adapted ? 29 : 4;
		do {
			const int j = 31 - __builtin_clz(more);
			more ^= 1u << j;
			int prefix = __builtin_clz(rest | 1), bits = prefix < 4 ? rice : prefix - 3 + rice, value;
			if (used + prefix + 1 + bits > AHEAD) {
				take_bins(b, ahead, used);
				ahead = look_ahead(b, bytes);
				rest = ahead << (32 - AHEAD);
				used = 0;
				prefix = __builtin_clz(rest | 1);
				bits = prefix < 4 ? rice : prefix - 3 + rice;
			}
			if (used + prefix + 1 + bits > AHEAD) {
				l->bins = *b;
				value = read_long(l, rice);
				*b = l->bins;
				ahead = look_ahead(b, bytes);
				rest = ahead << (32 - AHEAD);
			} else {
				value = (~rest << prefix << 1 >> 1 >> (31 - bits)) + ((prefix < 4 ? prefix : (1 << (prefix - 3)) + 2) << rice);
				used += prefix + 1 + bits;
				rest = rest << prefix << 1 << bits;
			}
			int16_t *const level = levels + r->places[j];
			const int old = *level, size = (old < 0 ? -old : old) + value;
			if (size > 3 << rice && rice < most)
				rice++;
			if (!begun) {
				/* Section 9.3.4.2.6 */
				if (value >= 3 << (*r->adapted >> 2))
					++*r->adapted;
				else if (2 * value < 1 << (*r->adapted >> 2) && *r->adapted)
					--*r->adapted;
				begun = 1;
			}
			sum += value;
			all |= size;
			*level = to_level(old < 0 ? -size : size);
		} while (more);
	}
	take_bins(b, ahead, used);
	if (hidden && (sum + count + __builtin_popcount(above) + (two > 0)) & 1) {
		int16_t *const level = levels + r->places[__builtin_ctz(found)];
		*level = to_level(-*level);
	}
	return all;
}

STEP void
read_levels(Lane *l, Tree *t, Block *block, int plane)
{
	const Sequence *const s = l->sequence;
	const Picture *const p = l->picture;
	const int size = block->size, color = plane > 0;
	uint8_t *const states = l->states;
	const uint8_t *const bytes = l->bytes;
	Bins b = l->bins;
	const int skipped = p->skips_transform && !l->exact && size <= p->max_skip && decide_and_keep(&b, bytes, states + SKIP + color);
	const int plain = l->exact || skipped;
	block->kind = l->exact ? EXACT : skipped ? SKIPPED : TRANSFORM;
	block->qp = plane_qp(l, plane);
	block->levels = t->used;
	int16_t *const levels = t->levels + 16 * t->used;
	t->used += 1 << (2 * size - 4);

	/* Section 7.4.9.11: the order. 0: diagonals, 1: rows, 2: columns */
	const int turned = size == 2 || (size == 3 && (!color || s->chroma == 3));
	const int scan = !turned ? 0 : block->mode >= 22 && block->mode <= 30 ? 1 : block->mode >= 6 && block->mode <= 14 ? 2 : 0;
	const int prefix_x = last_prefix(&b, bytes, states + LAST_X, size, plane), prefix_y = last_prefix(&b, bytes, states + LAST_Y, size, plane);
	int last_x = last_place(&b, bytes, prefix_x), last_y = last_place(&b, bytes, prefix_y);
	if (scan == 2) {
		const int x = last_x;
		last_x = last_y;
		last_y = x;
	}
	/* Where the squares of this size are in the tables */
	const int table = size < 4 ? 4 * (scan == 1) : size == 4 ? 8 : 24;
	const uint8_t *const squares = hevc_squares + table;
	const int first = size == 2 ? 0 : hevc_square_numbers[table + ((last_y >> 2) << (size - 2)) + (last_x >> 2)];
	const int last = hevc_level_numbers[scan][(last_y & 3) * 4 + (last_x & 3)];

	const int one_state = s->skip_context && plain, straight = s->straight && plain && (block->mode == 10 || block->mode == 26);
	uint8_t *const usual = states + LEVEL + (color ? 27 : 0), *const start = one_state ? states + LEVEL + 42 + color
		: usual + (size == 2 ? 0 : size == 3 ? (color || !scan ? 9 : 15) : color ? 12 : 21);
	const Reading r = {
		.first = one_state ? start : usual,
		.start = start,
		.others = one_state || color || size == 2 ? start : start + 3,
		.places = hevc_level_places[scan],
		.order = hevc_level_order[scan],
		.rows = one_state ? hevc_level_states + 15 : hevc_level_states + 5 * scan,
		.color = color,
		.hides = p->hides_signs && !l->exact && !straight,
		.adapted = s->adapts ? states + CONTEXTS + 2 * !color + plain : 0,
		.aligns = s->aligns
	};
	const int runs = !scan && size > 2 && !one_state;
	uint64_t coded = 0;
	int above = 0, all = 3;
	for (int i = first; i >= 0; i--) {
		if (b.at < NEEDED) {
			l->bins = b;
			feed(l);
			b = l->bins;
		}
		const int square = squares[i];
		/* Do the squares on the right and below have levels? Those at the edge of the block
		 * see others that aren't read yet. */
		const int around = ((coded & 0xfefefefefefefefe) >> ((square + 1) & 63) & 1) | (coded >> ((square + 8) & 63) & 1) << 1;
		const int middle = i && i < first;
		if (middle && !decide_and_keep(&b, bytes, states + GROUP + 2 * color + (around > 0)))
			continue;
		coded |= 1ull << square;
		uint8_t *const own = i ? r.others : r.start;
		const uint8_t *const row = r.rows[one_state ? 0 : size == 2 ? 4 : around];
		uint32_t found = i == first;
		int left = i == first ? last - 1 : 15;
		if (runs && (!around || around == 3)) {
			/* The first 10 places have the same state, and the next 5, or all of them. */
			const int second = around ? 0 : 5;
			if (left > second) {
				found = read_run(&b, bytes, own + row[15], left - second, found);
				left = second;
			}
			if (left > 0)
				found = read_run(&b, bytes, own + row[1], left, found);
		} else {
			found = read_found(&b, bytes, own, row, left, found);
		}
		if (middle && !found)
			found = 1;
		else if (i < first || last)
			found = 2 * found + decide_and_keep(&b, bytes, i ? own + row[0] : r.first);
		if (!found)
			continue;
		const int set = (i && !color ? 2 : 0) + above;
		all |= read_sizes(l, &b, &r, found, states + ABOVE_1 + 4 * set + 16 * color, states + ABOVE_2 + set + 4 * color, &above,
			levels + 16 * ((square >> 3 << (size - 2)) + (square & 7)));
	}
	l->bins = b;
	block->coded = coded;
	block->most = all < 0xffff ? all : 0xffff;
	block->single = !first && !last;
}
