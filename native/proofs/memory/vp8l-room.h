/* How many entries the second tables can use.
 *
 * In the linear order of 15-bit words, every prefix occupies 128 places.
 * The words of at most n bits occupy the first END_OF_LENGTH(n) places.
 * Among the first g prefixes, DEEPER(g, n) of them therefore still need a
 * code longer than n bits. A new second table first needs two entries,
 * then two more, then four, and so on until it covers its longest code.
 * See also Spec.Vp8lRoom for the bound starting from codeOf. */
#pragma once

_Static_assert(FIRST_BITS == 8 && MOST_CODE_BITS == 15, "sizes of the prefix tables");
#define END_OF_LENGTH(n) PLACE(any_ends[n], (n))
#define FINISHED_AT(n) (END_OF_LENGTH(n) >> 7)
#define DEEPER(g, n) ((g) > FINISHED_AT(n) ? (g) - FINISHED_AT(n) : 0)
#define ROOM_UP_TO(g) THROUGH(g, 14)
#define PREFIX_OF(first) (REVERSED(first) >> 7)
#define PLACED_UNTIL(first, end) ((first) < 0 ? (end) == 256 : (end) <= ROOM_UP_TO(PREFIX_OF(first) + 1))
#define PLACED_TO(s) PLACED_UNTIL((s)->first, (s)->end)

/* Only the opening of a table changes the amount needed. Remember
 * which prefix was charged, and the first still unused place. */
typedef struct { int first, end; } PaidSeconds;
#ifdef CLOSED_TABLES
static _Bool second_placed;
#endif
#define PAID_AT(p, f, n) ((p)->first == (f) && (p)->end == (n) && CLOSED(second_placed, PLACED_TO(p)))
#define SECOND_PAID(p, s) PAID_AT(p, (s)->first, (s)->end)
#define RECORD_PLACEMENT(p) whole(p) ALSO(second_placed)

/* At depth n every open branch has two children. The children are
 * either codewords of length n+1 or open branches at the next depth.
 * So the number of entries charged through n is at most the number
 * of long words up to n plus twice OPEN_AT(n), apart from rounding.
 * Each rounding to a whole prefix costs at most 2^(n - 8) - 1.
 * This is 120 in all, or only 57 if no word has length 15. */
#define OPEN_AT(n) (((1 << MOST_CODE_BITS) - any_first[(n) + 1]) >> (MOST_CODE_BITS - (n)))
#define ROUNDING(n) ((1 << ((n) - 7)) - ((n) - 6))
#define CHARGE(g, n, k) ((n) < (k) ? 0 : (1 << ((k) - 8)) * DEEPER(g, k))
#define THROUGH(g, n) (256 + 2 * DEEPER(g, 8) + CHARGE(g, n, 9) + CHARGE(g, n, 10) + \
	CHARGE(g, n, 11) + CHARGE(g, n, 12) + CHARGE(g, n, 13) + CHARGE(g, n, 14))
#define TABLES_COUNTED(used, n) ((used) <= 256 + any_ends[n] - any_ends[8] + 2 * OPEN_AT(n) + ROUNDING(n))

#ifdef PAY_DEPTH
#define PAYING(n) ((n) == 8 + PAY_DEPTH)
#else
#define PAYING(n) ((n) >= 8 && (n) < 14)
#endif

/* Only the two neighboring depths determine the new charge.
 * No earlier prefix or partial sum enters this calculation. Proof: z3; cases PAY_DEPTH:6 */
static void
pay_for_depth(int n, int used)
PROMISE(
	needs(PAYING(n) && CODES_COMPLETE && TABLES_COUNTED(used, n))
	writes()
	gives(TABLES_COUNTED(used + (1 << (n - 7)) * DEEPER(256, n + 1), n + 1))
)
{
	(void) n, (void) used;
}

/* Proof: z3 */
static void
count_tables(void)
PROMISE(
	needs(CODES_COMPLETE)
	writes()
	gives(ROOM_UP_TO(256) <= 256 + any_ends[15] - any_ends[8] + (any_ends[14] == any_ends[15] ? 57 : 120))
)
{
	/* Stop one charge earlier when there is no 15-bit word. */
	pay_for_depth(8, THROUGH(256, 8));
	pay_for_depth(9, THROUGH(256, 9));
	pay_for_depth(10, THROUGH(256, 10));
	pay_for_depth(11, THROUGH(256, 11));
	pay_for_depth(12, THROUGH(256, 12));
	if (any_ends[14] != any_ends[15])
		pay_for_depth(13, THROUGH(256, 13));
}

/* The smaller alphabets also save short codewords. Proof: z3 */
static void
tables_fit(int room)
PROMISE(
	needs(CODES_COMPLETE && ALPHABET_FITS(room))
	writes()
	gives(ROOM_UP_TO(256) <= room)
)
{
	count_tables();
}

/* With bits extra bits, the prefix has not been filled after all
 * codewords of length FIRST_BITS + bits - 1. The budget at this single
 * prefix therefore includes every doubling through 1 << bits. */
static void
prefix_fits(int room, int group, int bits, int previous, int end, PaidSeconds *paid, int first)
PROMISE(
	needs(object(paid, sizeof(*paid)) && first >= 0 && first < 256 && group == PREFIX_OF(first))
	needs(CODES_COMPLETE && ALPHABET_FITS(room) && group >= 0 && group < 256 && bits >= 1 && bits <= 7)
	needs(END_OF_LENGTH(7 + bits) < (group + 1) * TABLE_PLACES)
	needs(previous >= -1 && previous < 256 && end >= 256 && PAID_AT(paid, previous, end))
	needs(previous < 0 || group == PREFIX_OF(previous) + 1)
	writes(RECORD_PLACEMENT(paid))
	gives(PAID_AT(paid, first, end + (1 << bits)))
	gives(ROOM_UP_TO(group) + (1 << bits) <= ROOM_UP_TO(group + 1))
	gives(ROOM_UP_TO(group + 1) <= room)
	gives(end + (1 << bits) <= ROOM_UP_TO(group + 1) && end + (1 << bits) <= room)
)
{
	(void) group, (void) bits, (void) previous, (void) end;
	tables_fit(room);
	*paid = (PaidSeconds) { first, end + (1 << bits) };
}
