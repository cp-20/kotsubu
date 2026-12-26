/* The tables of vp8l-codes.c against prefix codes as RFC 1951 defines them, for all
 * lengths of up to 6 symbols and random ones of many. The definition that the proofs
 * use, in vp8l-codes.h, has to say the same. */
#include "check.h"
#include "../vp8l-codes.c"

int any_first[MOST_CODE_BITS + 1], any_ends[MOST_CODE_BITS + 1], any_k, any_n, any_bits, any_at;

enum { ALL_BITS = 1 << MOST_CODE_BITS };
static long good, bad, looked_up;
static int largest;                  /* table */

/* ---- RFC 1951, 3.2.2 ---- */

/* The codewords of all symbols with these lengths. 0 means that a symbol has none. */
static void
codewords(const int *lengths, int count, int *codes)
{
	int bl_count[MOST_CODE_BITS + 1] = { 0 }, next_code[MOST_CODE_BITS + 1], code = 0;
	for (int s = 0; s < count; s++)
		bl_count[lengths[s]]++;
	bl_count[0] = 0;
	for (int bits = 1; bits <= MOST_CODE_BITS; bits++) {
		code = (code + bl_count[bits - 1]) << 1;
		next_code[bits] = code;
	}
	for (int s = 0; s < count; s++)
		if (lengths[s])
			codes[s] = next_code[lengths[s]]++;
}

/* The symbol whose codeword these bits begin with, or -1. The first bit is the lowest one here, and
 * the highest one of a codeword. */
static int
decode(const int *lengths, const int *codes, int count, int bits)
{
	int found = -1, begins[MOST_CODE_BITS + 1] = { 0 };
	for (int n = 1; n <= MOST_CODE_BITS; n++)
		begins[n] = 2 * begins[n - 1] + (bits >> (n - 1) & 1);
	for (int s = 0; s < count; s++)
		if (lengths[s] && codes[s] == begins[lengths[s]]) {
			if (found >= 0)
				fail("%d symbols: symbols %d and %d for the bits %#x", count, found, s, bits);
			found = s;
		}
	return found;
}

/* How many entries the tables need, as in enough.mjs: a group of codewords with the same first bits has a table
 * for as many more bits as its longest one has. */
static int
entries_needed(const int *lengths, const int *codes, int count)
{
	int longest[1 << FIRST_BITS] = { 0 }, all = 1 << FIRST_BITS;
	for (int s = 0; s < count; s++)
		if (lengths[s] > FIRST_BITS) {
			int *const group = &longest[codes[s] >> (lengths[s] - FIRST_BITS)];
			if (lengths[s] > *group)
				*group = lengths[s];
		}
	for (int i = 0; i < 1 << FIRST_BITS; i++)
		all += longest[i] ? 1 << (longest[i] - FIRST_BITS) : 0;
	return all;
}

/* ---- Both compared ---- */

static void
print_lengths(char *text, const int *lengths, int count)
{
	*text = 0;
	for (int s = 0; s < count && s < 12; s++)
		text += sprintf(text, " %d", lengths[s]);
}

static void
check_code(const int *lengths, int count, int looks)
{
	uint16_t entries[MOST_SYMBOLS];
	int numbers[MOST_CODE_BITS + 1] = { 0 }, used = 0, codes[MOST_SYMBOLS];
	double space = 0;
	char name[80];
	print_lengths(name, lengths, count);
	for (int s = 0; s < count; s++)
		if (lengths[s]) {
			entries[used++] = s << 4 | lengths[s];
			numbers[lengths[s]]++;
			space += ldexp(1, -lengths[s]);
		}
	static PrefixCode c;
	const int right = used == 1 || space == 1;
	if (complete(&c, entries, used, numbers) != right) {
		fail("%d symbols,%s: %s", count, name, right ? "refused" : "accepted");
		return;
	}
	/* What the proofs call a complete code */
	for (int n = 1; n <= MOST_CODE_BITS; n++) {
		any_ends[n] = any_ends[n - 1] + numbers[n];
		any_first[n] = any_first[n - 1] + SIZE_BEFORE(n) * (1 << (16 - n));
	}
	if (CODES_COMPLETE != (space == 1))
		fail("%d symbols,%s: the proofs say something else about its space", count, name);
	good += right;
	bad += !right;
	if (!right)
		return;
	static uint16_t table[1 << 12], first[1 << 10];
	const int bits = 4 + some(7), single = used == 1 ? entries[0] >> 4 : -1;
	codewords(lengths, count, codes);
	const int room = used == 1 ? 1 << FIRST_BITS : entries_needed(lengths, codes, count);
	if (room > 1 << FIRST_BITS && build_table(table, room - 1, &c))
		fail("%d symbols,%s: %d entries were enough", count, name, room - 1);
	if (!build_table(table, room, &c))
		fail("%d symbols,%s: %d entries weren't enough", count, name, room);
	if (room > largest)
		largest = room;
	build_first_table(first, bits, &c);
	for (int i = 0; i < looks; i++) {
		any_bits = looks == ALL_BITS ? i : i < 64 ? i | some(ALL_BITS / 64) * 64 : some(ALL_BITS);
		const int symbol = used == 1 ? single : decode(lengths, codes, count, any_bits), size = used == 1 ? 0 : symbol < 0 ? 0 : lengths[symbol];
		const uint32_t entry = find_entry(table, room, any_bits);
		looked_up++;
		if (symbol < 0 || entry != (uint32_t) (symbol << 4 | size))
			fail("%d symbols,%s: %d with %d bits for %#x, not %d with %d", count, name, entry >> 4, entry & 15, any_bits, symbol, size);
		const int short_one = first[any_bits & (1 << bits) - 1];
		if (size > bits ? short_one != TOO_LONG : short_one != (symbol << 4 | size))
			fail("%d symbols,%s: %#x for %#x in a table with %d bits", count, name, short_one, any_bits, bits);
		if (used == 1)
			continue;
		/* What the proofs say about these bits. Codeword any_k is the only one that can have any_n bits. */
		int words = 0;
		for (any_n = 1; any_n <= MOST_CODE_BITS; any_n++) {
			any_k = any_ends[any_n - 1] + ((REVERSED(any_bits) - any_first[any_n]) >> (MOST_CODE_BITS - any_n));
			if (!ANY_CODEWORD)
				continue;
			words++;
			/* Also for short codewords: found_entry() needs it, and the sanitizer sees whether it has a value. */
			any_at = ANY_SECOND(table);
			if (any_n != size || c.entries[any_k] != (symbol << 4 | size) || !ANY_ENTRY(&c) || !TABLE_RIGHT(table, room, &c))
				fail("%d symbols,%s: the proofs say codeword %d with %d bits for %#x", count, name, any_k, any_n, any_bits);
		}
		if (words != 1)
			fail("%d symbols,%s: the proofs say %d codewords for %#x", count, name, words, any_bits);
	}
}

/* All lengths of so many symbols. Longer codewords than 6 bits can't be complete. */
static void
check_all(int count)
{
	int lengths[6] = { 0 };
	for (;;) {
		check_code(lengths, count, 128);
		int s = 0;
		while (s < count && ++lengths[s] > 6)
			lengths[s++] = 0;
		if (s == count)
			return;
	}
}

/* A complete code for some of the symbols: one codeword without bits, one of which becomes two again and again */
static void
check_random(int looks)
{
	int leaves[MOST_SYMBOLS] = { 0 }, used = 1;
	static int lengths[MOST_SYMBOLS];
	const int count = 2 + some(some(4) ? 300 : MOST_SYMBOLS - 1), most = 2 + some(count - 1), deep = some(2);
	for (int tries = 0; used < most && tries < 20 * most; tries++) {
		const int i = deep ? used - 1 - some(used < 3 ? used : 3) : (int) some(used);
		if (leaves[i] < MOST_CODE_BITS) {
			leaves[i]++;
			leaves[used++] = leaves[i];
		}
	}
	/* Each symbol gets one of the codewords that are left, or none. */
	for (int s = 0; s < count; s++) {
		const int left = count - s;
		if ((int) some(left) < used) {
			const int i = some(used);
			lengths[s] = leaves[i];
			leaves[i] = leaves[--used];
		}
		else
			lengths[s] = 0;
	}
	check_code(lengths, count, looks);
	/* One codeword is longer or shorter. */
	const int s = some(count);
	if (lengths[s]) {
		lengths[s] = lengths[s] == MOST_CODE_BITS || (lengths[s] > 1 && some(2)) ? lengths[s] - 1 : lengths[s] + 1;
		check_code(lengths, count, looks);
	}
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 200);
	for (int count = 1; count <= 6; count++)
		check_all(count);
	for (int i = 0; i < n; i++)
		check_random(i % 20 ? 300 : ALL_BITS);
	printf("codes: %ld complete, %ld refused, %ld times some bits, tables with up to %d entries\n", good, bad, looked_up, largest);
	return finish();
}
