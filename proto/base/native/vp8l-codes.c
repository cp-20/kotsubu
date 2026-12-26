#include "vp8l-codes.h"

/* In promises: how many codewords have each length, */
#define NUMBERS(numbers, most) every(n_, MOST_CODE_BITS + 1, (numbers)[n_] >= 0 && (numbers)[n_] <= (most))
/* and which second table is the last one */
#define SECOND_TABLES (first >= size && first <= room && bits >= 0 && bits <= MOST_CODE_BITS - FIRST_BITS && \
	prefix >= -1 && prefix < size && second >= 0 && second <= first - (1 << bits))

/* The next codeword with as many bits. They start with the lowest one, and nothing
 * comes after the one which has only ones. */
INLINE unsigned
next_code(unsigned code, unsigned size)
{
	const unsigned zeros = code ^ (size - 1);
	if (!zeros)
		return 0;
	const unsigned bit = 1u << (31 - __builtin_clz(zeros));
	return (code & (bit - 1)) | bit;
}

/* ---- Tables ---- */

/* Enter the codewords which have at most `bits` bits. Returns the next one. */
static unsigned
enter_short_codes(uint16_t *table, int bits, const PrefixCode *c)
PROMISE(
	needs(bits >= 4 && bits <= 10 && object(table, 2 << bits))
	needs(object(c, sizeof(PrefixCode)) && c->count > 1 && CODE_RIGHT(c))
	writes(bytes(table, 2 << bits))
	gives(returned < 1u << bits)
)
{
	unsigned code = 0;
	int k = 0;
	table[0] = TOO_LONG;
	for (int length = 1; length <= bits; length++)
	LOOP(
		writes(length, k, code, bytes(table, 2 << bits))
		keeps(length >= 1 && length <= bits + 1 && k >= 0 && k <= MOST_SYMBOLS && code < 1u << (length - 1))
		lessens(bits + 1 - length)
	)
	{
		/* The entries so far don't look at the new bit. */
		const int half = 1 << (length - 1);
		for (int i = 0; i < half; i += 8)
		LOOP(
			writes(i, bytes(table, 2 << bits))
			keeps(i >= 0 && i < half + 8 && i % 8 == 0)
			lessens(half + 8 - i)
		)
			wasm_v128_store(table + half + i, wasm_v128_load(table + i));
		for (; k < c->ends[length]; k++, code = next_code(code, 2 * half))
		LOOP(
			writes(k, code, bytes(table, 2 << bits))
			keeps(k >= 0 && k <= MOST_SYMBOLS && code < 2u * half)
			lessens(MOST_SYMBOLS - k)
		)
			table[code] = c->entries[k];
	}
	return code;
}

/* Two symbols in a complete code have one bit each, so the entries
 * alternate. A constant code uses the same symbol in both places. */
static void
fill_entries(uint16_t *table, int size, const PrefixCode *c)
PROMISE(
	needs(size >= 16 && size <= 1 << 10 && size % 8 == 0 && object(table, 2 * size))
	needs(object(c, sizeof(*c)) && c->count >= 1 && c->count <= 2)
	writes(bytes(table, 2 * size))
)
{
	const uint32_t pair = c->entries[0] | (uint32_t) c->entries[c->count - 1] << 16;
	for (int i = 0; i < size; i += 8)
	LOOP(
		writes(i, bytes(table, 2 * size))
		keeps(i >= 0 && i <= size && i % 8 == 0)
		lessens(size - i)
	)
		wasm_v128_store(table + i, wasm_i32x4_splat(pair));
}

void
build_first_table(uint16_t *table, int bits, const PrefixCode *c)
{
	if (c->count <= 2)
		fill_entries(table, 1 << bits, c);
	else
		enter_short_codes(table, bits, c);
}

/* How many bits need all codewords from the entry k on which begin with the same ones?
 * The first of them has this length. */
static int
more_bits(const PrefixCode *c, int k, int length)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && c->count > 1 && CODE_RIGHT(c))
	needs(length > FIRST_BITS && length <= MOST_CODE_BITS && k >= 0 && k <= MOST_SYMBOLS)
	writes()
	gives(returned >= 1 && returned <= MOST_CODE_BITS - FIRST_BITS)
)
{
	int bits = length - FIRST_BITS, free = (1 << bits) - (c->ends[length] - k);
	for (; free > 0 && FIRST_BITS + bits < MOST_CODE_BITS; bits++)
	LOOP(
		writes(bits, free)
		keeps(bits >= 1 && bits <= MOST_CODE_BITS - FIRST_BITS && free <= (MOST_SYMBOLS << (bits + 2)) - MOST_SYMBOLS)
		lessens(MOST_CODE_BITS - bits)
	)
		free = 2 * free - (c->ends[FIRST_BITS + bits + 1] - c->ends[FIRST_BITS + bits]);
	return bits;
}

int
build_table(uint16_t *table, int room, const PrefixCode *c)
{
	const int size = 1 << FIRST_BITS;
	if (c->count <= 2) {
		fill_entries(table, size, c);
		return 1;
	}
	unsigned code = enter_short_codes(table, FIRST_BITS, c);
	int first = size, second = 0, prefix = -1, bits = 0, k = c->ends[FIRST_BITS];
	for (int length = FIRST_BITS + 1; length <= MOST_CODE_BITS; length++)
	LOOP(
		writes(length, k, code, first, second, prefix, bits, bytes(table, 2 * room))
		keeps(length > FIRST_BITS && length <= MOST_CODE_BITS + 1 && k >= 0 && k <= MOST_SYMBOLS && code < 1u << (length - 1))
		keeps(SECOND_TABLES)
		lessens(MOST_CODE_BITS + 1 - length)
	)
		for (; k < c->ends[length]; k++, code = next_code(code, 1u << length))
		LOOP(
			writes(k, code, first, second, prefix, bits, bytes(table, 2 * room))
			keeps(k >= 0 && k <= MOST_SYMBOLS && code < 1u << length)
			keeps(SECOND_TABLES)
			lessens(MOST_SYMBOLS - k)
		)
		{
			if ((int) (code & (size - 1)) != prefix) {
				prefix = code & (size - 1);
				second = first;
				bits = more_bits(c, k, length);
				first += 1 << bits;
				if (first > room)
					return 0;
				table[prefix] = second << 4 | (FIRST_BITS + bits);
			}
			for (int i = code >> FIRST_BITS; i < 1 << bits; i += 1 << (length - FIRST_BITS))
			LOOP(
				writes(i, bytes(table, 2 * room))
				keeps(i >= 0 && i < 1 << 8)
				lessens((1 << 8) - i)
			)
				table[second + i] = c->entries[k] - FIRST_BITS;
		}
	return 1;
}

/* ---- Lengths ---- */

/* Sort the entries by their lengths, and check whether they are a complete code. There
 * are so many of each length. */
/* Proof: unwind complete.0:16 */
static int
complete(PrefixCode *c, const uint16_t *entries, int count, const int numbers[MOST_CODE_BITS + 1])
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && count >= 0 && count <= MOST_SYMBOLS && object(entries, 2 * count))
	needs(object(numbers, sizeof(int) * (MOST_CODE_BITS + 1)) && NUMBERS(numbers, MOST_SYMBOLS))
	writes(bytes(c, sizeof(PrefixCode)))
	gives(!returned || CODE_RIGHT(c))
)
{
	int next[MOST_CODE_BITS + 1], end = 0, space = 0;
	next[0] = c->ends[0] = 0;
	for (int i = 1; i <= MOST_CODE_BITS; i++) {
		next[i] = end;
		c->ends[i] = end += numbers[i];
		space = 2 * space + numbers[i];
	}
	c->count = count;
	if (count == 1) {
		c->entries[0] = entries[0] & ~15;
		return 1;
	}
	if (space != 1 << MOST_CODE_BITS || end != count)
		return 0;
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(next), bytes(c->entries, sizeof(c->entries)))
		keeps(i >= 0 && i <= count && every(n, MOST_CODE_BITS + 1, next[n] >= 0 && next[n] <= MOST_SYMBOLS + i))
		lessens(count - i)
	)
	{
		const int at = next[entries[i] & 15]++;
		/* There are never more than those which were counted. */
		if (at < MOST_SYMBOLS)
			c->entries[at] = entries[i];
	}
	return 1;
}

/* The first symbols, at least two of them, have codewords with this length. */
/* Proof: unwind same_lengths.0:17 */
static int
same_lengths(PrefixCode *c, int count, int length)
PROMISE(
	needs(object(c, sizeof(PrefixCode)) && count >= 2 && count <= MOST_SYMBOLS && length >= 1 && length <= MOST_CODE_BITS)
	writes(bytes(c, sizeof(PrefixCode)))
	gives(!returned || CODE_RIGHT(c))
)
{
	if (count != 1 << length)
		return 0;
	c->count = count;
	for (int i = 0; i <= MOST_CODE_BITS; i++)
		c->ends[i] = i < length ? 0 : count;
	vec entries = wasm_i16x8_add(wasm_i16x8_const(0, 16, 32, 48, 64, 80, 96, 112), wasm_i16x8_splat(length));
	for (int i = 0; i < count; i += 8)
	LOOP(
		writes(i, entries, bytes(c->entries, sizeof(c->entries)))
		keeps(i >= 0 && i < count + 8 && i % 8 == 0)
		lessens(count + 8 - i)
	)
	{
		wasm_v128_store(c->entries + i, entries);
		entries = wasm_i16x8_add(entries, wasm_i16x8_splat(8 << 4));
	}
	return 1;
}

/* The code for the lengths of the main one. Its own lengths come in this order. */
static const uint8_t order[19] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
static int
read_first_lengths(Vp8lBits *b, PrefixCode *c)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)))
	writes(b->at, bytes(c, sizeof(PrefixCode)))
	gives(!returned || CODE_RIGHT(c))
)
{
	uint8_t sizes[19] = { 0 };
	uint16_t entries[19];
	int numbers[MOST_CODE_BITS + 1] = { 0 }, n = 0;
	const int count = 4 + take_bits(b, 4);
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, b->at, whole(sizes))
		keeps(i >= 0 && i <= count && every(k_, 19, sizes[k_] < 8))
		lessens(count - i)
	)
		sizes[order[i]] = take_bits(b, 3);
	for (int i = 0; i < 19; i++)
	LOOP(
		writes(i, n, whole(entries), whole(numbers))
		keeps(i >= 0 && i <= 19 && n >= 0 && n <= i && NUMBERS(numbers, n))
		lessens(19 - i)
	)
		if (sizes[i]) {
			entries[n++] = i << 4 | sizes[i];
			numbers[sizes[i]]++;
		}
	return complete(c, entries, n, numbers);
}

static int
read_lengths(Vp8lBits *b, PrefixCode *c, int alphabet)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b))
	needs(object(c, sizeof(PrefixCode)) && alphabet >= DISTANCES && alphabet <= MOST_SYMBOLS)
	writes(b->at, bytes(c, sizeof(PrefixCode)))
	gives(!returned || CODE_RIGHT(c))
)
{
	enum { BITS = 7 };
	uint16_t table[1 << BITS], entries[MOST_SYMBOLS];
	int numbers[MOST_CODE_BITS + 1] = { 0 }, n = 0;
	if (!read_first_lengths(b, c))
		return 0;
	build_first_table(table, BITS, c);
	int most = alphabet;         /* lengths and repetitions that follow */
	if (take_bits(b, 1)) {
		const int bits = 2 + 2 * take_bits(b, 3);
		most = 2 + take_bits(b, bits);
		if (most > alphabet)
			return 0;
	}
	/* If there is only one length, no bits follow. So few bytes can have many of such codes. */
	const int only = c->count == 1 ? c->entries[0] >> 4 : 0;
	if (only >= 1 && only <= MOST_CODE_BITS && most > 1)
		return same_lengths(c, most, only);
	for (int i = 0, last = 8; i < alphabet && most--;)
	LOOP(
		writes(i, last, most, n, b->at, whole(entries), whole(numbers))
		keeps(i >= 0 && i <= alphabet && most >= 0 && n >= 0 && n <= i && last >= 1 && last <= 15 && NUMBERS(numbers, n))
		lessens(most)
	)
	{
		const uint32_t next = next_bits(b), entry = table[next & ((1 << BITS) - 1)], symbol = entry >> 4, size = entry & 15;
		b->at += size;
		if (symbol < 16) {
			if (symbol) {
				entries[n++] = i << 4 | symbol;
				numbers[symbol]++;
				last = symbol;
			}
			i++;
			continue;
		}
		const int more = symbol == 16 ? 2 : symbol == 17 ? 3 : 7;
		const int run = (symbol == 18 ? 11 : 3) + (next >> size & ((1 << more) - 1));
		b->at += more;
		if (run > alphabet - i)
			return 0;
		if (symbol == 16) {
			for (int k = 0; k < run; k++)
			LOOP(
				writes(k, n, whole(entries))
				keeps(k >= 0 && k <= run && n == entered(n) + k)
				lessens(run - k)
			)
				entries[n++] = (i + k) << 4 | last;
			numbers[last] += run;
		}
		i += run;
	}
	return complete(c, entries, n, numbers);
}

int
read_prefix_code(Vp8lBits *b, PrefixCode *c, int alphabet)
{
	if (!take_bits(b, 1))
		return read_lengths(b, c, alphabet) && !too_far(b);
	/* One or two symbols. Those beyond the alphabet don't count. */
	const int two = take_bits(b, 1), wide = take_bits(b, 1), first = take_bits(b, wide ? 8 : 1), second = two ? (int) take_bits(b, 8) : first;
	const int low = first < second ? first : second, high = first < second ? second : first;
	c->count = 0;
	if (low < alphabet)
		c->entries[c->count++] = low << 4 | 1;
	if (high < alphabet && high != low)
		c->entries[c->count++] = high << 4 | 1;
	for (int i = 0; i <= MOST_CODE_BITS; i++)
		c->ends[i] = i ? c->count : 0;
	if (c->count == 1)
		c->entries[0] &= ~15;
	return c->count && !too_far(b);
}
