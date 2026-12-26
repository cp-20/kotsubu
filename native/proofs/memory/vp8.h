/* What the levels of a macroblock have to be, for the proofs of ../../vp8/tokens.h.
 *
 * vp8_says() is step() in ../Spec/Vp8Places.lean, but one bool at a time, and
 * vp8_says_begin() is begin(). The reader calls them where it starts with a block, and for
 * each bool of a level. The compiler doesn't see that, and nothing else changes these
 * variables. test/readers/vp8-levels.mjs compares both programs.
 *
 * What a bool is, and what a level is if it comes from a table, are the subject of
 * test/formulas.mjs. */
#pragma once

/* VP8_WRONG: the block ends with a level of 0, which breaks a rule. */
enum { VP8_RUNNING, VP8_COMPLETE, VP8_WRONG };

/* What the next bool tells. Up to 10, this is also the number of its probability (13.2). */
enum {
	SAYS_MORE, SAYS_LEVEL, SAYS_LARGE, SAYS_ABOVE_4, SAYS_ABOVE_2, SAYS_4,
	SAYS_ABOVE_10, SAYS_ABOVE_6, SAYS_ABOVE_34, SAYS_ABOVE_18, SAYS_ABOVE_66,
	SAYS_REST,                   /* a bit of the rest of a level */
	SAYS_SIGN,
};

static struct {
	int status;
	int question;                /* for the next bool */
	/* The place of the next level, how large the one before was (up to 2), and whether it was
	 * 0. For the first one, `context` is about the neighbours. */
	int place, context, after_zero;
	int found;                   /* the level at any_place */
	int kind;                    /* of the block */
	int watched;                 /* Is it any_block? Nobody looks at the levels of the others. */
} said;

/* A level above 4 */
static struct {
	int least, range;            /* 5, 7, 11, 19, 35 or 67, and the place of this number in this list */
	int bits, number;            /* So many bits of the rest are known, with this number. */
} said_size;

/* The state behind the last bool. Only bools and more bits may change it. */
static struct {
	uint32_t at, range;
	uint64_t value;
	/* Was a bool read when nothing was left? The definition stops there (`Decoder.complete` in
	 * ../Spec/Vp8Bits.lean, and `Left` in ../Spec/Vp8Places.lean). */
	int missing;
} said_bools;
/* The same where the macroblock began, for a reader that reads it again */
static struct {
	uint32_t at, range;
	uint64_t value;
} said_start;
/* The partition of this row had no byte from the start, so nothing can come from it. */
static int said_empty;

/* The blocks of a macroblock. With 2 bits for each one: how many of the neighbours in other
 * macroblocks have levels, and EMPTY, ONE or MANY */
static struct {
	int large, next;
	Found outside, found;
	int level;                   /* number any_block, any_place */
	int wrong;                   /* A block has broken a rule. */
} said_blocks;

/* The tables for a kind of blocks while they are made: whether any byte of any row is right, and
 * whether any probability is there. For the proofs, these numbers stand for the bytes themselves.
 * Only functions that say so can change them, so nothing else can write to the tables. */
static struct {
	int row, chance;
	int band, context;           /* of the next rows */
} said_tables;

/* Any place of any block, and any of all probabilities, with its value */
anything(any_block);
anything(any_place);
anything(any_chance);
anything(any_probability);
/* Any byte of any row in the tables. It is right if it's a part of the answers that
 * test/formulas.mjs has for the probabilities of the row. */
anything(any_large);             /* Is it in the table for larger levels? */
anything(any_band);
anything(any_context);
anything(any_range);
anything(any_byte);
/* All bytes of these tables are right. */
_Bool __CPROVER_uninterpreted_vp8_right(const void *tables, int kind);
/* Any column of macroblocks, and any partition with levels */
anything(any_column);
anything(any_part);
/* Any sample of the picture: its place in the planes */
anything(any_sample);

/* Section 13.3. A level goes to the place that its number has in the zigzag order. The rows are in pairs. */
static const uint8_t vp8_says_bands[16] = { 0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7 };
static const uint8_t vp8_says_zigzag[16] = { 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15 };
/* The number of any_place in this order */
static const uint8_t vp8_says_order[16] = { 0, 2, 1, 4, 5, 7, 6, 12, 3, 9, 8, 10, 11, 14, 13, 15 };
#define VP8_PAIRED(k) ((k) / 8 * 8 + 2 * ((k) % 4) + (k) / 4 % 2)

/* The bits of the rest */
static const uint8_t vp8_says_bits[6] = { 1, 2, 3, 4, 5, 11 }, vp8_says_least[6] = { 5, 7, 11, 19, 35, 67 };
static const uint8_t vp8_says_rest[6 * 11] = {
	159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	165, 145, 0, 0, 0, 0, 0, 0, 0, 0, 0,
	173, 148, 140, 0, 0, 0, 0, 0, 0, 0, 0,
	176, 155, 140, 135, 0, 0, 0, 0, 0, 0, 0,
	180, 157, 141, 134, 130, 0, 0, 0, 0, 0, 0,
	254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129,
};

/* The place of a probability in the list for all kinds of blocks */
#define VP8_CHANCE(kind, band, context, i) (((kind) * 8 + (band)) * 64 + (context) * 16 + (i))

/* Before the first level of a block, whose place is 0 or 1 */
static void
vp8_says_begin(int kind, int first, int context)
{
	said.status = VP8_RUNNING;
	said.question = SAYS_MORE;
	said.place = first;
	said.context = context;
	said.after_zero = 0;
	said.found = 0;
	said.kind = kind;
}

/* Is this the probability of the next bool? */
static int
vp8_says_chance(int chance)
{
	if (said.question == SAYS_SIGN)
		return chance == 128;
	if (said.question == SAYS_REST)
		return chance == vp8_says_rest[11 * said_size.range + said_size.bits];
	return VP8_CHANCE(said.kind, vp8_says_bands[said.place], said.context, said.question) != any_chance || chance == any_probability;
}

/* A level was read, whose absolute value has this context for the next one. */
static void
vp8_says_level(int level, int context)
{
	if (VP8_PAIRED(vp8_says_zigzag[said.place]) == any_place)
		said.found = level;
	said.place++;
	said.context = context;
	said.after_zero = !context;
	said.question = context ? SAYS_MORE : SAYS_LEVEL;
	if (said.place == 16)
		said.status = context ? VP8_COMPLETE : VP8_WRONG;
}

/* The rest of a level above 4 follows. */
static void
vp8_says_range(int range)
{
	said_size.range = range;
	said_size.least = vp8_says_least[range];
	said_size.bits = said_size.number = 0;
	said.question = SAYS_REST;
}

static void
vp8_says_size(int size)
{
	said_size.least = size;
	said_size.number = 0;
	said.question = SAYS_SIGN;
}

/* The next bool is this one. */
static void
vp8_says(int one)
{
	switch (said.question) {
	case SAYS_MORE:
		if (one)
			said.question = SAYS_LEVEL;
		else
			said.status = VP8_COMPLETE;
		break;
	case SAYS_LEVEL:
		if (one)
			said.question = SAYS_LARGE;
		else
			vp8_says_level(0, 0);
		break;
	case SAYS_LARGE:
		if (one)
			said.question = SAYS_ABOVE_4;
		else
			vp8_says_size(1);
		break;
	case SAYS_ABOVE_4:
		said.question = one ? SAYS_ABOVE_10 : SAYS_ABOVE_2;
		break;
	case SAYS_ABOVE_2:
		if (one)
			said.question = SAYS_4;
		else
			vp8_says_size(2);
		break;
	case SAYS_4:
		vp8_says_size(3 + one);
		break;
	case SAYS_ABOVE_10:
		said.question = one ? SAYS_ABOVE_34 : SAYS_ABOVE_6;
		break;
	case SAYS_ABOVE_6:
		vp8_says_range(one);
		break;
	case SAYS_ABOVE_34:
		said.question = one ? SAYS_ABOVE_66 : SAYS_ABOVE_18;
		break;
	case SAYS_ABOVE_18:
		vp8_says_range(2 + one);
		break;
	case SAYS_ABOVE_66:
		vp8_says_range(4 + one);
		break;
	case SAYS_REST:
		said_size.number = 2 * said_size.number + one;
		if (++said_size.bits == vp8_says_bits[said_size.range])
			vp8_says_size(said_size.least + said_size.number);
		break;
	default:
		vp8_says_level(one ? -said_size.least : said_size.least, said_size.least > 1 ? 2 : 1);
	}
}

/* ---- The reader ---- */

/* The reader is where the last bool has left it. */
#define VP8_AT(b, bits, size) (said_bools.at == (b)->at && said_bools.value == (bits) && said_bools.range == (size))
#define VP8_BOOLS(b) VP8_AT(b, (b)->value, (b)->range)
/* The reader doesn't refuse a file that the definition can read: as long as that never had to stop,
 * `missing` is as it was at first. `first` is before() or entered(). */
#define VP8_ACCEPTS(b, first) (said_bools.missing || (!first(said_bools.missing) && (b)->missing == first((b)->missing)))

static void
vp8_says_before(const Bools *b, int chance)
{
	__CPROVER_assert(said.status == VP8_RUNNING && VP8_BOOLS(b), "nothing else has read bits");
	__CPROVER_assert(vp8_says_chance(chance), "this bool has another probability");
	said_bools.missing |= NOTHING_LEFT(b->at, b->value, b->end);
}

static void
vp8_says_after(const Bools *b, int one)
{
	said_bools.at = b->at;
	said_bools.value = b->value;
	said_bools.range = b->range;
	vp8_says(one);
}

/* More bits come behind those that are there. */
static void
vp8_says_filling(const Bools *b)
{
	__CPROVER_assert(said_bools.at == b->at && said_bools.value == b->value, "nothing else has read bits");
}

static void
vp8_says_filled(const Bools *b)
{
	said_bools.at = b->at;
	said_bools.value = b->value;
}

static void
vp8_says_tables(void)
{
	said_tables.row = said_tables.chance = 0;
}

static void
vp8_says_row(int band, int context)
{
	said_tables.band = band;
	said_tables.context = context;
}

/* ---- Macroblocks ---- */

/* The lowest bit of a block, and of the four blocks in a column of brightness */
#define VP8_BIT(block) (1ull << 2 * (block))
#define VP8_COLUMN(first) (VP8_BIT(first) | VP8_BIT((first) + 4) | VP8_BIT((first) + 8) | VP8_BIT((first) + 12))
/* These have a neighbour above in the same macroblock, 4 or 2 blocks before, */
#define VP8_LOWER (VP8_COLUMN(5) | VP8_COLUMN(6) | VP8_COLUMN(7) | VP8_COLUMN(8)) & ~(VP8_BIT(17) | VP8_BIT(18) | VP8_BIT(19) | VP8_BIT(20))
#define VP8_LOWER_COLORS (VP8_BIT(19) | VP8_BIT(20) | VP8_BIT(23) | VP8_BIT(24))
/* and these have one on the left, which is the block before. */
#define VP8_RIGHT (VP8_COLUMN(2) | VP8_COLUMN(3) | VP8_COLUMN(4) | VP8_BIT(18) | VP8_BIT(20) | VP8_BIT(22) | VP8_BIT(24))
#define VP8_ONES 0x1555555555555ull
#define VP8_FULL ((said_blocks.found | said_blocks.found >> 1) & VP8_ONES)
#define VP8_CONTEXTS (said_blocks.outside + (VP8_FULL << 8 & (VP8_LOWER)) + (VP8_FULL << 4 & VP8_LOWER_COLORS) + (VP8_FULL << 2 & VP8_RIGHT))

static void
vp8_says_blocks(int large, Found outside)
{
	said_blocks.large = large;
	said_blocks.next = !large;
	said_blocks.outside = outside;
	said_blocks.found = 0;
	said_blocks.level = said_blocks.wrong = 0;
}

static void
vp8_says_block(int i)
{
	__CPROVER_assert(i == said_blocks.next, "no block is missing");
	const int kind = i == 0 ? SECOND : i >= 17 ? COLOR : said_blocks.large ? WITHOUT_FIRST : COMPLETE;
	vp8_says_begin(kind, kind == WITHOUT_FIRST, VP8_CONTEXTS >> 2 * i & 3);
	said.watched = i == any_block;
}

/* What is known about a block that began at place `first` */
#define VP8_KEPT(first) (said.place == (first) ? EMPTY : said.place == 1 ? ONE : MANY)
/* The first level of a block can come from another block. */
#define VP8_HAS_PLACE(kind) (any_place >= 0 && any_place < 16 && (any_place > 0 || (kind) != WITHOUT_FIRST))
#define VP8_LEVELS(levels) (!said.watched || !VP8_HAS_PLACE(said.kind) || (levels)[any_place] == said.found)

/* The reader has these levels. */
static void
vp8_says_block_end(int i, const int16_t levels[16])
{
	__CPROVER_assert(said.status != VP8_RUNNING, "the block has ended");
	__CPROVER_assert(VP8_LEVELS(levels), "a level is another one");
	said_blocks.found |= (Found) VP8_KEPT(said.kind == WITHOUT_FIRST) << 2 * i;
	said_blocks.next = i + 1;
	said_blocks.wrong |= said.status == VP8_WRONG;
	if (i == any_block)
		said_blocks.level = said.found;
}

#define VP8_BLOCK_HAS_PLACE (any_block >= 0 && any_block < BLOCKS && VP8_HAS_PLACE(said_blocks.large && any_block > 0 && any_block < 17 ? WITHOUT_FIRST : COMPLETE))
/* The blocks before the next one still have the levels that were read, */
#define VP8_KEPT_LEVELS(levels) (!VP8_BLOCK_HAS_PLACE || any_block >= said_blocks.next || (levels)[any_block][any_place] == said_blocks.level)
/* and the others have none. */
#define VP8_EMPTY(levels, i, large) (any_block < (i) || any_block >= BLOCKS || any_place < 0 || any_place > 15 || \
	((large) && any_place == 0 && any_block > 0 && any_block < 17) || (levels)[any_block][any_place] == 0)

static void
vp8_says_second(const int16_t levels[16])
{
	__CPROVER_assert(any_block != 0 || !VP8_BLOCK_HAS_PLACE || levels[any_place] == said_blocks.level, "a level is another one");
}

/* ---- For promises ---- */

/* What vp8_says() changes */
#define VP8_SAID said.status, said.question, said.place, said.context, said.after_zero, said.found, said_size, said_bools
#define VP8_SAID_BLOCKS VP8_SAID, said.kind, said.watched, said_blocks
#define VP8_START (said.kind == WITHOUT_FIRST)
/* Levels are 0 until they are read. */
#define VP8_UNREAD (any_place < 0 || any_place > 15 || said.found == 0 || vp8_says_order[any_place] < said.place)
#define VP8_NUMBERS (VP8_UNREAD && said.kind >= 0 && said.kind < KINDS && said.context >= 0 && said.context <= 2 && said.after_zero >= 0 && said.after_zero <= 1)
/* A block has another bool, */
#define VP8_READING (VP8_NUMBERS && said.status == VP8_RUNNING && said.place >= VP8_START && said.place < 16)
/* which is the first one of a level, */
#define VP8_ASKS (VP8_READING && said.question == (said.after_zero ? SAYS_LEVEL : SAYS_MORE) && \
	(said.place == VP8_START ? !said.after_zero : said.after_zero == !said.context))
/* or of the block. */
#define VP8_BEGINS (VP8_ASKS && said.place == VP8_START)
/* A level was the last thing that was read. Its sign has made the range even. */
#define VP8_AFTER_LEVEL (VP8_NUMBERS && said.place > VP8_START && said.place <= 16 && said.after_zero == !said.context && \
	said.status == (said.place < 16 ? VP8_RUNNING : said.context ? VP8_COMPLETE : VP8_WRONG) && \
	(said.place == 16 || said.question == (said.context ? SAYS_MORE : SAYS_LEVEL)) && \
	said_bools.range >= 128 && said_bools.range <= 255 && (!said.context || said_bools.range % 2 == 0))
#define VP8_ENDED (VP8_UNREAD && (said.status == VP8_COMPLETE || said.status == VP8_WRONG) && said.place >= VP8_START && said.place <= 16)
#define VP8_PLACE(place) VP8_PAIRED(vp8_says_zigzag[place])

/* A mark behind the bits is there, or there is no more data that it could be needed for. */
#define VP8_LOADED(b, bits) ((bits) != 0 || (b)->end - (b)->at < 4)
/* The reader can go on with or without the tables, and doesn't refuse what the definition can read. */
#define VP8_GOES_ON(b, first) (VP8_LOADED(b, (b)->value) && VP8_ACCEPTS(b, first))
/* At the end of a block, the lowest value for more levels is also the size of the interval below it. */
#define VP8_BEHIND_END(t) ((t)->end >> 24 && !((t)->end & 0xff0000) && said_bools.range == ((t)->end >> 24) << __builtin_clz((t)->end) && \
	said_bools.value == (t)->value << __builtin_clz((t)->end))

/* The probabilities are right: those of all kinds, of one, */
#define VP8_ALL_CHANCES(p) (any_chance < 0 || any_chance >= KINDS * 512 || ((const uint8_t *) (p))[any_chance] == any_probability)
#define VP8_CHANCES(p, kind) (any_chance < (kind) * 512 || any_chance >= ((kind) + 1) * 512 || ((const uint8_t *) (p))[any_chance - (kind) * 512] == any_probability)
/* and the first n for a band and a context */
#define VP8_SOME_CHANCES(p, band, context, n) (any_chance < 0 || any_chance / 16 != VP8_CHANCE(said.kind, band, context, 0) / 16 || \
	any_chance % 16 >= (n) || (p)[any_chance % 16] == any_probability)
#define VP8_ROW_CHANCES(p, n) VP8_SOME_CHANCES(p, vp8_says_bands[said.place], said.context, n)
#define VP8_BAND_CHANCES(p, context, n) VP8_SOME_CHANCES(p, said_tables.band, context, n)

/* ---- Tables ---- */

/* Where the rows for a range begin, in the table for larger levels, or in the one for the first
 * place of a block or all others. Behind a level that isn't 0, only even ranges have a row. */
#define VP8_LARGE_AT(band, context, range) (offsetof(Tables, large) + (384 * (band) + 128 * (context) + (range) - 128) * 16)
#define VP8_FIRST_AT(context, range) (offsetof(Tables, first) + (128 * (context) + (range) - 128) * 16)
#define VP8_NEXT_AT(band, context, range) (offsetof(Tables, next) + ((band) - 1) / 2 * 8192 + ((band) - 1) % 2 * 16 + VP8_NEXT(range, context))

/* Eight rows have become right, which are so many bytes apart. All others stay. */
#define VP8_MAKES(to, distance) (said_tables.row == (VP8_HAS_BYTE(said.kind) && VP8_BYTE(said.kind) >= __CPROVER_POINTER_OFFSET(to) && \
	VP8_BYTE(said.kind) - __CPROVER_POINTER_OFFSET(to) < 8 * (distance) && \
	(VP8_BYTE(said.kind) - __CPROVER_POINTER_OFFSET(to)) % (distance) < 16 ? 1 : before(said_tables.row)))
/* What has been made so far */
#define VP8_MADE(band, context, range) (said_tables.chance && (!VP8_BEFORE_ROW(said.kind, band, context, range) || said_tables.row))
/* These are the right places for the rows of eight ranges. */
#define EIGHT(F, ...) (F(0, __VA_ARGS__) && F(1, __VA_ARGS__) && F(2, __VA_ARGS__) && F(3, __VA_ARGS__) && F(4, __VA_ARGS__) && F(5, __VA_ARGS__) && \
	F(6, __VA_ARGS__) && F(7, __VA_ARGS__))
#define VP8_FIRST_PLACE(i, to, ranges, context) (__CPROVER_POINTER_OFFSET(to) + 16 * i == VP8_FIRST_AT(context, wasm_u16x8_extract_lane(ranges, i)))
#define VP8_NEXT_PLACE(i, to, ranges, context) (__CPROVER_POINTER_OFFSET(to) + 32 * i == VP8_NEXT_AT(said_tables.band, context, wasm_u16x8_extract_lane(ranges, i)))
#define VP8_LARGE_PLACE(i, to, ranges, context) (__CPROVER_POINTER_OFFSET(to) + 16 * i == VP8_LARGE_AT(said_tables.band, context, wasm_u16x8_extract_lane(ranges, i)))

/* The row for this range in the second table. The first one has 128 ranges for each context. */
#define VP8_NEXT(range, context) ((uint32_t) ((context) ? 64 * (context) + (range) / 2 : (range) - 128) * 32)
#define VP8_ROW (said.place == VP8_START ? (said_bools.range - 128 + 128 * said.context) * 16 : VP8_NEXT(said_bools.range, said.context))
#define VP8_FROM(place) ((place) == VP8_START ? offsetof(Tables, first) : \
	offsetof(Tables, next[(vp8_says_bands[place] - 1) / 2]) + (vp8_says_bands[place] - 1) % 2 * sizeof(Small))
/* Where the byte is in the tables for this kind */
#define VP8_BYTE(kind) (any_byte + (any_large ? VP8_LARGE_AT(any_band, any_context, 128 + any_range) : \
	any_band == ((kind) == WITHOUT_FIRST) ? VP8_FIRST_AT(any_context, 128 + any_range) : \
	VP8_NEXT_AT(any_band, any_context, any_context ? 128 + 2 * any_range : 128 + any_range)))
#define VP8_HAS_BYTE(kind) (any_band >= ((kind) == WITHOUT_FIRST) && any_band <= 7 && any_context >= 0 && any_context <= 2 && any_range >= 0 && \
	any_range < (!any_large && any_context && any_band > ((kind) == WITHOUT_FIRST) ? 64 : 128) && any_byte >= 0 && any_byte < 16)
/* It is in front of this row. */
#define VP8_BEFORE_ROW(kind, band, context, range) (VP8_HAS_BYTE(kind) && (any_band < (band) || \
	(any_band == (band) && (any_context < (context) || (any_context == (context) && any_range < (range))))))
#define VP8_TABLES(t, kind) __CPROVER_uninterpreted_vp8_right(t, kind)
#define VP8_ALL_TABLES(all) (VP8_TABLES(&(all)[0], 0) && VP8_TABLES(&(all)[1], 1) && VP8_TABLES(&(all)[2], 2) && VP8_TABLES(&(all)[3], 3))

/* ---- Between two blocks ---- */

/* The blocks with a neighbour in the macroblock above, and those with one in the macroblock on the left */
#define VP8_HIGHEST (VP8_BIT(0) | VP8_BIT(1) | VP8_BIT(2) | VP8_BIT(3) | VP8_BIT(4) | VP8_BIT(17) | VP8_BIT(18) | VP8_BIT(21) | VP8_BIT(22))
#define VP8_FIRST (VP8_BIT(0) | VP8_COLUMN(1) | VP8_BIT(17) | VP8_BIT(19) | VP8_BIT(21) | VP8_BIT(23))
/* So many neighbours in other macroblocks are possible: up to 2 for blocks with both, and up to 1 for the others. */
#define VP8_OUTSIDE(contexts) (!((contexts) & ~(3 * (VP8_HIGHEST & VP8_FIRST) | VP8_HIGHEST | VP8_FIRST)) && \
	!((contexts) & (contexts) >> 1 & VP8_HIGHEST & VP8_FIRST))
/* The contexts of all other blocks, from bit 11 on, are in front of what is known about the blocks
 * before. Contexts that have been used are below them. */
#define VP8_STATE(state) (said_blocks.next >= !said_blocks.large && said_blocks.next <= BLOCKS && !(said_blocks.found >> 2 * said_blocks.next) && \
	(said_blocks.large || !(said_blocks.found & 3)) && \
	((state) & ~2047ull) == (VP8_CONTEXTS >> 2 * said_blocks.next) * 2048 + (said_blocks.next ? said_blocks.found << (64 - 2 * said_blocks.next) : 0))
#define VP8_ROW_IS(row) (said_bools.range >= 128 && said_bools.range <= 255 && (row) == (said_bools.range - 128) * 16)
/* A level of brightness that second_transform() doesn't change */
#define VP8_OTHERS(blocks) (blocks)[((unsigned) any_block - 1) & 15][any_place & 15 ? any_place & 15 : 1]

/* ---- From levels to changes ---- */

/* What the last transform of a block had at any_place: the level, its step, and what it became. If it
 * looked at the first level only, it was alone. */
static struct {
	int calls, level, step, result, alone;
} said_transform;
/* The same for the block of first levels, and what any_block got from there */
static struct {
	int calls, level, step, first;
} said_second;
/* The transform of any_block */
static struct {
	int calls, level, step, result, alone;
} said_change;
/* The number that the blocks of transform_blocks() begin with */
static int said_part_from;
#define VP8_SAID_CHANGES said_transform, said_second, said_change
#define VP8_PLACE_IN (any_place & 15)

static void
vp8_says_transform(const int16_t b[16], int step, int alone)
{
	said_transform.calls += said_transform.calls < 2;
	said_transform.level = b[VP8_PLACE_IN];
	said_transform.step = (uint16_t) step;
	said_transform.alone = alone;
}

static void
vp8_says_transformed(const int16_t b[16])
{
	said_transform.result = b[VP8_PLACE_IN];
}

/* The step of any_place in both vectors of transform_block() */
/* The prover has its own vectors. The test in ../../test/readers/vp8-levels.c uses those of the compiler. */
#ifdef CBMC
#define VP8_WORDS_OF(v) (v).h
#else
#define VP8_WORDS_OF(v) ((int16_t __attribute__((vector_size(16)))) (v))
#endif
#define VP8_STEP(first, others) (uint16_t) VP8_WORDS_OF(VP8_PLACE_IN < 8 ? (first) : (others))[VP8_PLACE_IN & 7]

/* If there was a transform since the last call, it was for this block. */
static void
vp8_says_changed(int i)
{
	if (i == any_block && said_transform.calls) {
		said_change.calls += said_change.calls < 2 ? said_transform.calls : 0;
		said_change.level = said_transform.level;
		said_change.step = said_transform.step;
		said_change.result = said_transform.result;
		said_change.alone = said_transform.alone;
	}
	said_transform.calls = 0;
}

static void
vp8_says_second_transform(const int16_t levels[16], const uint16_t steps[2])
{
	said_second.calls += said_second.calls < 2;
	said_second.level = levels[VP8_PLACE_IN];
	said_second.step = steps[VP8_PLACE_IN > 0];
}

static void
vp8_says_firsts(int16_t (*blocks)[16])
{
	said_second.first = blocks[((unsigned) any_block - 1) & 15][0];
}

/* In transform_blocks(): what is known about any_block, and its number at any_place */
static void
vp8_says_part_from(int from)
{
	said_part_from = from;
}

#define VP8_IN_PART ((unsigned) any_block - said_part_from)
#define VP8_OTHER_PART(found) (VP8_IN_PART >= 8 + 8 * SIXTEEN(found))
#define VP8_FOUND_IN(found) (VP8_IN_PART < 16 ? (int) ((found) >> 2 * VP8_IN_PART & 3) : 0)
#define VP8_BLOCK_IN(blocks, found) (blocks)[VP8_IN_PART & (7 | SIXTEEN(found) * 8)][any_place & 15]
/* It was transformed once, or not at all without these bits. A block of another part stays as it was. */
#define VP8_BLOCK_CHANGED(now, steps, bits, was) ((bits) ? said_change.calls == 1 && said_change.level == (was) && said_change.result == (now) && \
	(said_change.step == (steps)[VP8_PLACE_IN > 0] || (said_change.alone && VP8_PLACE_IN > 0)) && said_change.alone == !((bits) & MANY) : said_change.calls == 0 && (now) == (was))
#define VP8_CHANGE_STAYS(first) (said_change.calls == first(said_change.calls) && said_change.level == first(said_change.level) && \
	said_change.step == first(said_change.step) && said_change.result == first(said_change.result) && said_change.alone == first(said_change.alone))

/* Nothing of this macroblock is transformed yet. */
#define VP8_UNCHANGED (said_transform.calls == 0 && said_second.calls == 0 && said_change.calls == 0)
#define vp8_says_unchanged() ((void) (said_transform.calls = said_second.calls = said_change.calls = 0))

/* What any_block gets from the block of first levels */
#define VP8_FROM_SECOND (said_second.calls ? said_second.first : 0)
/* The steps for any_place in the block of first levels, and in any_block. Promises take them from before the changes were
 * written: CBMC doesn't know them any more behind that. */
#define VP8_SECOND_STEP(steps) (steps)[SECOND][VP8_PLACE_IN > 0]
#define VP8_ANY_STEP(steps, large) (steps)[(any_block >= 17) * COLOR + (any_block < 17) * !(large) * COMPLETE][VP8_PLACE_IN > 0]
/* The two bits of a block fit to its levels. */
#define VP8_BITS_FIT(next) (any_block < 0 || any_block >= BLOCKS || any_block >= (next) || ((said_blocks.found >> 2 * any_block & 3) == EMPTY ? !VP8_BLOCK_HAS_PLACE || said_blocks.level == 0 : \
	(said_blocks.found >> 2 * any_block & 3) == ONE ? !VP8_BLOCK_HAS_PLACE || any_place == 0 || said_blocks.level == 0 : (said_blocks.found >> 2 * any_block & 3) == MANY))
/* The level that has to be transformed */
#define VP8_TO_CHANGE (VP8_BLOCK_HAS_PLACE ? said_blocks.level : VP8_FROM_SECOND)
/* The block of first levels had one transform, with its own levels and steps, or it has no level. */
#define VP8_SECOND_IS(done, step_) (any_block != 0 || any_place < 0 || any_place > 15 || (!said_second.calls ? !(done) || !said_blocks.large || said_blocks.level == 0 : \
	said_second.calls == 1 && said_blocks.large && said_second.level == said_blocks.level && said_second.step == (step_)))
/* So did any_block, and `now` is still what has come out. Without a transform, there is nothing to add. */
#define VP8_CHANGE_IS(now, step_) (!VP8_IN(1, BLOCKS) || (said_change.calls == 0 ? VP8_TO_CHANGE == 0 && (now) == 0 : \
	said_change.calls == 1 && said_change.level == VP8_TO_CHANGE && said_change.result == (now) && \
	(any_place > 0 && said_change.alone ? said_change.level == 0 : said_change.step == (step_))))

/* In read_quickly(): that is so for the blocks before the next one. The others still wait for it. */
#define VP8_FIRSTS_ARE(levels, first) (!VP8_IN(1, 17) || !said_blocks.large || (levels)[any_block][0] == (first))
#define VP8_CHANGES_UP_TO(levels, steps, second) (VP8_BITS_FIT(said_blocks.next) && said_transform.calls == 0 && \
	((second) ? VP8_SECOND_IS(1, VP8_SECOND_STEP(steps)) : said_second.calls == 0) && (!VP8_IN(1, BLOCKS) || (any_block < said_blocks.next ? \
		VP8_CHANGE_IS((levels)[any_block][any_place], VP8_ANY_STEP(steps, said_blocks.large)) : said_change.calls == 0 && VP8_FIRSTS_ARE(levels, VP8_FROM_SECOND))))

/* ---- Small predictions ---- */

/* The last block that was drawn: its mode, and what it had at any_place of the edge, of the changes and of the samples */
static struct {
	int calls, mode, edge, change, sample;
} said_draw;
/* The same for block any_block of brightness */
static struct {
	int calls, mode, edge, change, sample;
} said_small;
#define VP8_SAID_SMALL said_draw, said_small
/* A sample of a vector. CBMC can't look up a number that it doesn't know in one that isn't in memory. The tests that run
 * this program have the vectors of the compiler. */
#ifdef CBMC
#define VP8_LANE_AT(v, i) (int) (((i) & 8 ? (v).l[1] : (v).l[0]) >> 8 * ((i) & 7) & 255)
#else
typedef uint8_t Vp8Lanes __attribute__((vector_size(16)));
#define VP8_LANE_AT(v, i) (int) ((Vp8Lanes) (v))[(i) & 15]
#endif

static void
vp8_says_draw(v128_t edge, int mode, const int16_t change[16])
{
	said_draw.calls += said_draw.calls < 2;
	said_draw.mode = mode;
	said_draw.edge = VP8_LANE_AT(edge, VP8_PLACE_IN);
	said_draw.change = change[VP8_PLACE_IN];
}
static void
vp8_says_sample(v128_t samples)
{
	said_draw.sample = VP8_LANE_AT(samples, VP8_PLACE_IN);
}

/* If a block was drawn since the last call, it was this one. */
static void
vp8_says_drew(int i)
{
	if (i == any_block && said_draw.calls) {
		said_small.calls += said_small.calls < 2 ? said_draw.calls : 0;
		said_small.mode = said_draw.mode;
		said_small.edge = said_draw.edge;
		said_small.change = said_draw.change;
		said_small.sample = said_draw.sample;
	}
	said_draw.calls = 0;
}
static void
vp8_says_undrawn(void)
{
	said_draw.calls = said_small.calls = 0;
}

/* The edge of a block goes from its lower left side over the corner to the right (12.3). Its first and last samples are there
 * twice or three times. This is the place of number k in the macroblock for the block in this column and row. */
#define VP8_EDGE_X(column, k) (4 * (column) - 1 + ((k) < 6 ? 0 : (k) > 13 ? 8 : (k) - 5))
#define VP8_EDGE_Y(row, k) (4 * (row) - 1 + ((k) > 4 ? 0 : (k) == 0 ? 4 : 5 - (k)))
/* The sample at (x, y) of a macroblock, or of its neighbours, which are as they were at `first`. All rows of blocks have the
 * same ones on the right (12.3). */
#define VP8_SAMPLE_AT(first, to, above, right, left, corner, column, row) ((column) > 15 ? first((right)[(column) & 3]) : (row) < 0 ? (column) < 0 ? first((corner)->y) : first((above)->y[(column) & 15]) : \
	(column) < 0 ? first((left)->y[(row) & 15]) : VP8_LANE_AT((to)->y[((row) & 12) + (((column) & 15) >> 2)], 4 * ((column) & 3) + ((row) & 3)))
#define VP8_SMALL_BLOCK (((unsigned) any_block - 1) & 15)
#define VP8_NOW(x) (x)
#define VP8_SMALL_EDGE(first, to, above, right, left, corner) \
	VP8_SAMPLE_AT(first, to, above, right, left, corner, VP8_EDGE_X((int) VP8_SMALL_BLOCK % 4, VP8_PLACE_IN), VP8_EDGE_Y((int) VP8_SMALL_BLOCK / 4, VP8_PLACE_IN))

/* ---- Macroblocks behind each other ---- */

/* This is `next` of ../Spec/Vp8LevelRows.lean: which blocks have levels in the last macroblock of
 * any_column, and in the last one of this row. Only the lower bit of each block is used. */
static struct {
	int x, y;                    /* the next macroblock */
	Found above, left;
	Found outside;               /* what the reader takes from both sides */
} said_rows;
/* The samples at any_place of the last row of the macroblock that was drawn last in any_column, or 127 before the first row.
 * They are as they were drawn, before the edges are smoothed. */
static struct {
	int y, color;
} said_canvas;
/* The partition any_part between two of its rows */
static struct {
	uint32_t at, range, end;     /* The end never changes. */
	uint64_t value;
	int missing;                 /* It's empty. */
} said_part;

/* What a macroblock with these blocks adds to the contexts of the one below, and of the one on the right */
#define VP8_ABOVE(full) (((full) & 1) + ((full) >> 24 & 0x154) + ((full) >> 4 & (VP8_BIT(17) | VP8_BIT(18) | VP8_BIT(21) | VP8_BIT(22))))
#define VP8_LEFT(full) (((full) & 1) + ((full) >> 6 & VP8_COLUMN(1)) + ((full) >> 2 & (VP8_BIT(17) | VP8_BIT(19) | VP8_BIT(21) | VP8_BIT(23))))
/* Without a block for the first levels, the last one still counts. */
#define VP8_KEEP(large, before, full) ((large) ? (full) : ((before) & 1) | ((full) & ~1ull))

/* The contexts for a macroblock between these two */
static uint64_t
vp8_says_sides(Found above, Found left)
{
	return VP8_ABOVE(above) + VP8_LEFT(left);
}

static void
vp8_says_macroblock(int x, int skipped, int large, uint64_t above, uint64_t left)
{
	__CPROVER_assert(x == said_rows.x, "no macroblock is missing");
	__CPROVER_assert(x != any_column || above == VP8_ABOVE(said_rows.above), "this comes from the macroblock above");
	__CPROVER_assert(left == VP8_LEFT(said_rows.left), "this comes from the macroblock on the left");
	__CPROVER_assert(x != any_column || above + left == vp8_says_sides(said_rows.above, said_rows.left), "these are the contexts");
#ifdef CBMC
	/* The promises about any_column are true for each column, and so for this one. Here, it's enough which
	 * bits can be set. */
	__CPROVER_assume(!(above & ~VP8_HIGHEST));
#endif
	said_rows.outside = above + left;
	if (skipped) {
		vp8_says_blocks(large, said_rows.outside);
		said_blocks.next = BLOCKS;
	}
}

static void
vp8_says_macroblock_end(int x, int large)
{
	__CPROVER_assert(said_blocks.next == BLOCKS && said_blocks.large == large, "all blocks are there");
	__CPROVER_assert(said_blocks.outside == said_rows.outside, "the contexts are those from both sides");
	if (x == any_column)
		said_rows.above = VP8_KEEP(large, said_rows.above, VP8_FULL);
	said_rows.left = VP8_KEEP(large, said_rows.left, VP8_FULL);
	said_rows.x++;
}

/* The reader begins with a macroblock. The definition could go on until here. */
#define VP8_AT_START (said_bools.at == said_start.at && said_bools.value == said_start.value && said_bools.range == said_start.range)
static void
vp8_says_begins(const Bools *b)
{
	__CPROVER_assert(VP8_BOOLS(b), "nothing else has read bits");
	said_start.at = said_bools.at;
	said_start.value = said_bools.value;
	said_start.range = said_bools.range;
	said_bools.missing = 0;
	vp8_says_unchanged();
}

/* It goes back there. */
static void
vp8_says_again(const Bools *b)
{
	said_bools.at = said_start.at;
	said_bools.value = said_start.value;
	said_bools.range = said_start.range;
	said_bools.missing = 0;
	vp8_says_unchanged();
	__CPROVER_assert(VP8_BOOLS(b), "the macroblock is read again from its start");
}

/* The partitions take turns. */
static void
vp8_says_new_row(const Bools *b, int part, int parts)
{
	__CPROVER_assert(part == said_rows.y % parts, "the row is in this partition");
	__CPROVER_assert(part != any_part || (b->at == said_part.at && b->value == said_part.value && b->range == said_part.range && b->end == said_part.end && b->missing == said_part.missing), "it goes on where it was, up to the same end");
	said_rows.x = 0;
	said_rows.left = 0;
	said_bools.at = b->at;
	said_bools.value = b->value;
	said_bools.range = b->range;
	said_empty = b->missing;
}

static void
vp8_says_row_end(const Bools *b, int part)
{
	if (part == any_part) {
		said_part.at = b->at;
		said_part.value = b->value;
		said_part.range = b->range;
		said_part.missing = 0;
	}
	said_rows.y++;
}

/* The picture begins: there is nothing above its first row, and all partitions are where they start. */
static void
vp8_says_opened(const Bools *parts, int last_part)
{
	said_canvas.y = said_canvas.color = 127;
	said_rows.x = said_rows.y = 0;
	said_rows.above = said_rows.left = said_rows.outside = 0;
	if (any_part >= 0 && any_part <= last_part) {
		const Bools *b = &parts[any_part];
		said_part.at = b->at;
		said_part.range = b->range;
		said_part.end = b->end;
		said_part.value = b->value;
		said_part.missing = b->missing;
	}
}

/* In promises: nothing is left in the changes of the macroblock before. */
#define VP8_IN(first, end) (any_block >= (first) && any_block < (end) && any_place >= 0 && any_place < 16)
#define VP8_IN_SECOND(c) (c)->second[0][any_place & 15]
#define VP8_IN_Y(c) (c)->y[((unsigned) any_block - 1) & 15][any_place & 15]
#define VP8_IN_COLOR(c) (c)->color[((unsigned) any_block - 17) & 7][any_place & 15]
/* The first number of a block of brightness can come from the block of first levels. If it isn't 0, all others change. So the
 * proofs look at it, too. */
#define VP8_FIRST_OF_Y(c) (c)->y[((unsigned) any_block - 1) & 15][0]
#define VP8_IN_CHANGES(c) (any_block == 0 ? VP8_IN_SECOND(c) : any_block < 17 ? VP8_IN_Y(c) : VP8_IN_COLOR(c))
/* The levels are still there, and nothing else. */
#define VP8_ONLY_LEVELS(c) (!VP8_IN(0, BLOCKS) || (VP8_IN_CHANGES(c) == (VP8_BLOCK_HAS_PLACE ? said_blocks.level : 0) && (!said_blocks.large || !VP8_IN(1, 17) || VP8_FIRST_OF_Y(c) == 0)))
#define VP8_NO_CHANGE(c) ((!VP8_IN(1, 17) || VP8_FIRST_OF_Y(c) == 0) && (!VP8_IN(0, 1) || VP8_IN_SECOND(c) == 0) && (!VP8_IN(1, 17) || VP8_IN_Y(c) == 0) && (!VP8_IN(17, BLOCKS) || VP8_IN_COLOR(c) == 0))
/* The same for levels in a loop. In a promise, CBMC would not follow this index behind the first member of Changes. */
#define VP8_NO_LEVEL(levels) ((!VP8_IN(0, BLOCKS) || (levels)[any_block][any_place] == 0) && (!VP8_IN(1, 17) || (levels)[any_block][0] == 0))
/* The followed block has none, or it is one of these blocks, or in one of these parts of a macroblock. */
#define VP8_CHANGED_BLOCKS(none, found, spread) ((none) || ((found) >> 2 * any_block & 3) || \
	(VP8_IN(1, 17) && ((spread) >> 2 * (any_block - 1) & 3)))
#define VP8_CHANGED_PARTS(none, parts) ((none) || (VP8_IN(1, 17) && ((parts) & 1)) || (VP8_IN(17, BLOCKS) && ((parts) & 2)))
/* ---- Whole macroblocks ---- */

/* What the last large prediction had: its mode, whether there is something above and on the left, whether changes were added,
 * and at any_place, the samples on both sides, and those of any_block with its changes. The same for colors */
typedef struct {
	int mode, up, side, changed, above, left, corner, change, sample;
} SaidLarge;
static SaidLarge said_large, said_colors;
/* What changes with a macroblock, and with whole rows */
#define VP8_SAID_PARTS VP8_SAID_SMALL, said_large, said_colors
#define VP8_SAID_DRAWN VP8_SAID_PARTS, said_canvas
#define VP8_COLOR_BLOCK (((unsigned) any_block - 17) & 7)
#define VP8_COLOR_CORNER(corner) (VP8_PLACE_IN < 8 ? (corner)->u : (corner)->v)

static void
vp8_says_large(const Changes *c, int changed, int mode, const Border *above, const Border *left, const Corner *corner, int up, int side)
{
	said_large = (SaidLarge) { .mode = mode, .up = up, .side = side, .changed = changed != 0, .above = above->y[VP8_PLACE_IN], .left = left->y[VP8_PLACE_IN],
		.corner = corner->y, .change = VP8_IN_Y(c) };
}

static void
vp8_says_large_end(const Blocks *to)
{
	said_large.sample = VP8_LANE_AT(to->y[VP8_SMALL_BLOCK], VP8_PLACE_IN);
}

static void
vp8_says_colors(const Changes *c, int changed, int mode, const Border *above, const Border *left, const Corner *corner, int up, int side)
{
	said_colors = (SaidLarge) { .mode = mode, .up = up, .side = side, .changed = changed != 0, .above = above->color[VP8_PLACE_IN], .left = left->color[VP8_PLACE_IN],
		.corner = VP8_COLOR_CORNER(corner), .change = VP8_IN_COLOR(c) };
}

static void
vp8_says_colors_end(const Blocks *to)
{
	said_colors.sample = VP8_LANE_AT(to->color[VP8_COLOR_BLOCK], VP8_PLACE_IN);
}

/* The prediction had all of this. */
#define VP8_LARGE_IS(said, mode_, up_, side_, changed_, above_, left_, corner_, change_, sample_) ((said).mode == (mode_) && (said).up == (up_) && (said).side == (side_) && \
	(said).changed == (changed_) && (said).above == (above_) && (said).left == (left_) && (said).corner == (corner_) && (said).change == (change_) && (said).sample == (sample_))
/* The last row and column of a macroblock are above and on the left of the next ones. The corner is what was above its last column. */
#define VP8_KEEPS_SIDES(first, b, above_, left_, corner_) ( \
	(above_)->y[VP8_PLACE_IN] == VP8_LANE_AT((b)->y[12 + VP8_PLACE_IN / 4], 4 * (VP8_PLACE_IN % 4) + 3) && (left_)->y[VP8_PLACE_IN] == VP8_LANE_AT((b)->y[VP8_PLACE_IN / 4 * 4 + 3], 12 + VP8_PLACE_IN % 4) && \
	(above_)->color[VP8_PLACE_IN] == VP8_LANE_AT((b)->color[VP8_PLACE_IN / 8 * 4 + 2 + VP8_PLACE_IN / 4 % 2], 4 * (VP8_PLACE_IN % 4) + 3) && \
	(left_)->color[VP8_PLACE_IN] == VP8_LANE_AT((b)->color[VP8_PLACE_IN / 8 * 4 + 1 + VP8_PLACE_IN / 4 % 2 * 2], 12 + VP8_PLACE_IN % 4) && \
	(corner_)->y == first((above_)->y[15]) && (corner_)->u == first((above_)->color[7]) && (corner_)->v == first((above_)->color[15]))
/* The next row gets the samples of the canvas from above. */
#define VP8_CANVAS(d) (!VP8_HAS_COLUMN(d) || (VP8_COLUMN_SAMPLES(d, y) == said_canvas.y && VP8_COLUMN_SAMPLES(d, color) == said_canvas.color))
/* Macroblock x was drawn into these blocks. */
static void
vp8_says_canvas(int x, const Blocks *b)
{
	if (x == any_column) {
		said_canvas.y = VP8_LANE_AT(b->y[12 + VP8_PLACE_IN / 4], 4 * (VP8_PLACE_IN % 4) + 3);
		said_canvas.color = VP8_LANE_AT(b->color[VP8_PLACE_IN / 8 * 4 + 2 + VP8_PLACE_IN / 4 % 2], 4 * (VP8_PLACE_IN % 4) + 3);
	}
}

/* Where macroblock x is until it's in the picture */
#define VP8_DRAWN_AT(d, x) (&(d)->blocks[(x) % DRAWN_AT_ONCE])
/* any_column can also be the one behind the last macroblock. Its samples are as before. */
#define VP8_OTHER_COLUMN(d, x) (any_column >= 0 && any_column <= (d)->across && any_column != (x))
#define VP8_ANY_COLUMN(d) (any_column >= 0 && any_column <= (d)->across ? any_column : 0)
#define VP8_COLUMN_SAMPLES(d, member) (d)->above[VP8_ANY_COLUMN(d)].samples.member[VP8_PLACE_IN]
/* Column x begins with 127, and nothing else changes. */
#define VP8_STARTED_COLUMN(d, member, x, first) (VP8_COLUMN_SAMPLES(d, member) == ((x) == VP8_ANY_COLUMN(d) ? 127 : first(VP8_COLUMN_SAMPLES(d, member))))

/* ---- The rows of the picture that are in memory ---- */

/* The place of any_sample, and where its plane begins. So many rows of macroblocks are in front of it in this plane if each
 * one has 16 rows of brightness, or as many bytes as 4 of these for a color. */
#define VP8_SAMPLE ((uint32_t) any_sample)
#define VP8_PLANE_ROWS(d) PRODUCT((d)->room, (d)->rows.stride)
#define VP8_IN_PLANES(d) (VP8_SAMPLE < 24 * VP8_PLANE_ROWS(d))
#define VP8_OF_BRIGHTNESS(d) (VP8_SAMPLE < 16 * VP8_PLANE_ROWS(d))
#define VP8_PLANE_OF_SAMPLE(d) (VP8_OF_BRIGHTNESS(d) ? 0 : VP8_SAMPLE < 20 * VP8_PLANE_ROWS(d) ? 16 * VP8_PLANE_ROWS(d) : 20 * VP8_PLANE_ROWS(d))
#define VP8_BYTES_OF_ROWS(d, n) ((VP8_OF_BRIGHTNESS(d) ? 16 : 4) * PRODUCT(n, (d)->rows.stride))
/* It's in the rows that are in memory and before row `next`. */
#define VP8_IN_ROWS(d, next) (VP8_IN_PLANES(d) && VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) < VP8_BYTES_OF_ROWS(d, (next) - (d)->first))
/* It is finished: the edges of later macroblocks only reach into the last eight rows of brightness, or four of each color. */
#define VP8_FINISHED(d, next) (VP8_IN_ROWS(d, next) && \
	VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) + (VP8_OF_BRIGHTNESS(d) ? 8 : 2) * (d)->rows.stride < VP8_BYTES_OF_ROWS(d, (next) - (d)->first))
/* So many rows of macroblocks go away before the next one gets room. */
#define VP8_ROWS_GONE(d) ((d)->next - (d)->first < (d)->room ? 0 : (d)->next - (d)->first - (d)->kept - 1)
/* Where any_sample was before that. This is only asked for the rows that stay. */
#define VP8_SAMPLE_BEFORE(d) (VP8_ROWS_GONE(d) == 0 ? VP8_SAMPLE : VP8_SAMPLE - VP8_PLANE_OF_SAMPLE(d) < VP8_BYTES_OF_ROWS(d, (d)->kept + 1) ? VP8_SAMPLE + VP8_BYTES_OF_ROWS(d, VP8_ROWS_GONE(d)) : 0)
/* The same for one move of all planes: whether any_sample is in one of the rows that move, and how far it comes */
#define VP8_IN_PLANE(first, size) (VP8_SAMPLE >= (first) && VP8_SAMPLE - (first) < (size))
#define VP8_MOVES(plane, size) (VP8_IN_PLANE(0, 16 * (size)) || VP8_IN_PLANE(16 * (plane), 4 * (size)) || VP8_IN_PLANE(20 * (plane), 4 * (size)))
#define VP8_MOVE_SIZE(size, from) ((VP8_SAMPLE < 16 * (size) ? 16 : 4) * (from))
#define VP8_SAMPLE_IN(d) (d)->planes[VP8_IN_PLANES(d) ? VP8_SAMPLE : 0]
#define VP8_MOVED_SAMPLE(d) (d)->planes[VP8_IN_PLANES(d) ? VP8_SAMPLE_BEFORE(d) : 0]

/* The rows that stay are in memory. The promises need this fact about products before the rows move. */
static void
vp8_says_moved(const Vp8Reader *d)
{
	const int gone = VP8_ROWS_GONE(d);
	if (gone)
		inside(gone, d->kept + 1, d->room, d->rows.stride);
	(void) product(d->room, d->rows.stride);
}

/* The blocks that have levels above and on the left */
#define VP8_HAS_COLUMN(d) (any_column >= 0 && any_column < (d)->across)
#define VP8_FULL_ABOVE(d) (d)->above[VP8_HAS_COLUMN(d) ? any_column : 0].full
#define VP8_SIDES(d) ((!VP8_HAS_COLUMN(d) || VP8_FULL_ABOVE(d) == VP8_ABOVE(said_rows.above)) && (d)->left.full == VP8_LEFT(said_rows.left))
/* The reader has the right probabilities. */
#define VP8_RIGHT_CHANCES(d) (VP8_ALL_CHANCES((d)->chances) && ((d)->tables == NULL || VP8_ALL_TABLES((d)->tables)))

/* ---- Between reading the levels of a row and drawing it ---- */

/* What any_column of this row got from its levels: the number that is followed, and which parts get some */
static struct {
	int number, parts;
} said_waiting;
#define VP8_CHANGES_OF(d) (d)->changes[VP8_HAS_COLUMN(d) ? any_column : 0]
/* It still has exactly that. */
#define VP8_WAITS(d) (VP8_IN_CHANGES(&VP8_CHANGES_OF(d)) == said_waiting.number && VP8_CHANGES_OF(d).parts == said_waiting.parts && \
	VP8_CHANGED_PARTS(VP8_NO_CHANGE(&VP8_CHANGES_OF(d)), said_waiting.parts))
/* The first x columns have been read, and nothing is left in the others from the row before. */
#define VP8_WAITING(d, x) (!VP8_HAS_COLUMN(d) || any_column >= (x) || VP8_WAITS(d))
#define VP8_CLEAN(d, x) (!VP8_HAS_COLUMN(d) || any_column < (x) || VP8_NO_CHANGE(&VP8_CHANGES_OF(d)))
/* The first x columns have been drawn, and all others still wait for it. */
#define VP8_DRAWN(d, x) (!VP8_HAS_COLUMN(d) || any_column >= (x) || VP8_NO_CHANGE(&VP8_CHANGES_OF(d)))
#define VP8_WAITING_FROM(d, x) (!VP8_HAS_COLUMN(d) || any_column < (x) || VP8_WAITS(d))
/* Before column x is read. VP8_CLEAN is a promise about any column, so it's true for this one, too. */
static void
vp8_says_any_column(const Vp8Reader *d, int x)
{
	__CPROVER_assert(x != any_column || VP8_NO_CHANGE(&d->changes[x]), "nothing is left from the row before");
#ifdef CBMC
	__CPROVER_assume(VP8_NO_CHANGE(&d->changes[x]));
#endif
}

/* It was read, */
static void
vp8_says_waiting(const Vp8Reader *d, int x, int skipped)
{
	__CPROVER_assert(!skipped || d->changes[x].parts == 0, "no part of a skipped macroblock changes");
	if (x == any_column) {
		said_waiting.number = VP8_IN_CHANGES(&d->changes[x]);
		said_waiting.parts = d->changes[x].parts;
	}
}

/* and is drawn now. Again, the promise is about any column. */
static void
vp8_says_drawn(const Vp8Reader *d, int x)
{
	__CPROVER_assert(x != any_column || (VP8_IN_CHANGES(&d->changes[x]) == said_waiting.number && d->changes[x].parts == said_waiting.parts),
		"these are the changes from the levels of this macroblock");
#ifdef CBMC
	__CPROVER_assume(VP8_CHANGED_PARTS(VP8_NO_CHANGE(&d->changes[x]), d->changes[x].parts));
#endif
}

/* A partition where the next macroblock can begin */
#define VP8_CAN_BEGIN(b) (VP8_LOADED(b, (b)->value) && (!(b)->missing || said_empty))
/* All between two rows: the probabilities, the changes, which row is next, the blocks above it, and the partitions */
#define VP8_KNOWN_NUMBERS(d) (VP8_RIGHT_CHANCES(d) && VP8_CLEAN(d, 0))
#define VP8_KNOWN_ROW(d) (said_rows.y == (d)->next && (!VP8_HAS_COLUMN(d) || VP8_FULL_ABOVE(d) == VP8_ABOVE(said_rows.above)))
#define VP8_KNOWN_PARTS(d) (((d)->last_part & ((d)->last_part + 1)) == 0 && every(part, 8, part > (d)->last_part || VP8_LOADED(&(d)->parts[part], (d)->parts[part].value)) && \
	(any_part < 0 || any_part > (d)->last_part || ((d)->parts[any_part].at == said_part.at && (d)->parts[any_part].value == said_part.value && \
		(d)->parts[any_part].range == said_part.range && (d)->parts[any_part].end == said_part.end && \
		(d)->parts[any_part].missing == said_part.missing)))
#define VP8_SAID_ROWS VP8_SAID_BLOCKS, VP8_SAID_CHANGES, said_part_from, said_rows, said_start, said_empty, said_waiting
/* What vp8_open() says at its end, and promises for the first row */
#define VP8_OPEN_LEVELS(d) vp8_says_opened((d)->parts, (d)->last_part)
#define VP8_OPEN_LEVELS_MEANS(d) writes(said_rows, said_part, said_canvas) gives(returned || VP8_CANVAS(d)) \
	gives(returned || VP8_RIGHT_CHANCES(d)) gives(returned || VP8_KNOWN_ROW(d)) gives(returned || VP8_KNOWN_PARTS(d))

/* All tables are there. */
static void
vp8_says_tables_end(const Tables *t)
{
#ifdef CBMC
	__CPROVER_assert(VP8_MADE(8, 0, 0), "a row is missing");
	/* That is true for any byte, and this is what the word means. */
	__CPROVER_assume(VP8_TABLES(t, said.kind));
#endif
	(void) t;
}
