/* What only rare JPEG files need: arithmetic coding, lossless files, samples with other
 * numbers of bits, and unusual sampling factors. This code is simple, and not fast.
 * jpeg-reader.c includes it behind what both need to know about scans and samples. */

/* ---- Blocks ---- */

/* In promises: a row of a scan with one of these codings, up to `stop` */
#define RARE_ROW(s, stop) \
	SCAN(s) SCAN_OUTPUT(s) \
	needs((s)->x >= 0 && (s)->x <= (stop) && (stop) <= (s)->across)
/* and one that takes its bits from the input like the fast functions */
#define PLAIN_ROW(s, stop) \
	RARE_ROW(s, stop) SCAN_INPUT(s) \
	needs(BITS(&(s)->bits)) \
	writes((s)->x, (s)->bits.bits, (s)->bits.count, (s)->bits.at, bytes((s)->last_dc, sizeof((s)->last_dc)), whole((s)->coefficients)) \
	gives(BITS(&(s)->bits) && (s)->x >= before((s)->x) && (s)->x <= (stop)) \
	gives(returned || (s)->x > before((s)->x) || (s)->x == (stop) || before((s)->bits.at) < (s)->bits.floor)
/* and part k of it */
#define RARE_PART(s, k) needs(object(s, sizeof(*(s))) && SCAN_FITS(s) && (k) >= 0 && (k) < (s)->parts) needs(PART_FITS(s, k))

/* The block of a part in MCU x, for all sampling factors */
INLINE int16_t *
part_block(const Scan *s, const Part *p, int x)
{
	return (int16_t *) (row_of(s, p) + (size_t) (x * p->step + p->x) * BLOCK_BYTES(p->scale));
}

/* A size of a difference, which its code tells, and the difference. Returns 0 if there
 * is no such code, or if it is for larger ones than `most`. Lossless files have a single
 * one with 16 bits, which needs no other bits. */
INLINE int
any_difference(const Codes *c, Cursor *in, int most, int *change)
PROMISE(
	needs(object(c, sizeof(*c)) && object(in, sizeof(*in)) && object(change, sizeof(*change)))
	writes(*change, in->bits, in->count)
	gives(returned ? *change >= -(1 << 15) && *change <= 1 << 15 : in->count == before(in->count))
	gives(before(in->count) - in->count <= 31)
)
{
	const uint32_t next = in->bits >> 48;
	const int n = code_length(c, next), size = n > MOST_CODE ? 17 : symbol_of(c, next, n);
	if (size > most)
		return 0;
	*change = size > 15 ? 1 << 15 : difference(n << 10 | size << 6, in->bits);
	drop(in, size > 15 ? n : n + size);
	return 1;
}

/* What a scan with first coefficients has of a block of part k. most: the bits of a
 * difference */
INLINE int
plain_block(const Scan *s, int k, Cursor *in, uint32_t *sums, int16_t *block, int most)
PROMISE(
	RARE_PART(s, k) SCAN_INPUT(s)
	needs(object(sums, SUMS) && object(block, BLOCK_BYTES(s->part[k].scale)))
	needs(object(in, sizeof(*in)) && within(s->bits.bytes + BLOCK_INPUT, in->at, s->bits.bytes + INPUT_TOP))
	writes(*in, whole(sums), bytes(block, BLOCK_BYTES(s->part[k].scale)))
	gives(within(s->bits.bytes, in->at, before(in->at)))
	gives(POSITION(s->bits.bytes, in->at, in->count) >= POSITION(s->bits.bytes, before(in->at), before(in->count)) - MOST_LOOKUPS * MOST_DROPPED)
)
{
	const Part *const p = &s->part[k];
	refill(in);
	if (s->high) {
		*block += (int) (in->bits >> 63) << s->low;
		drop(in, 1);
		return 1;
	}
	int change = 0;
	if (!any_difference(&s->codes[p->dc], in, most, &change))
		return 0;
	sums[p->component] += change;
	int left = s->last ? 63 : 0;
	while (left > 0)
	LOOP(
		writes(left, *in, bytes(block, BLOCK_BYTES(p->scale)))
		keeps(left > -BEYOND && left <= 63 && LOOKED(s->bits.bytes, in, PASSED_SINCE(left)))
		lessens(left + BEYOND)
	)
	{
		refill(in);
		const uint32_t e = slow_code(&s->codes[p->ac], in->bits, 0);
		if (!e)
			return 0;
		drop(in, e);
		left += STEP_OF(e);
		store(block, p->scale, PLACES_OF(p->scale), left, VALUE_OF(e));
	}
	*block = sums[p->component] << s->low;
	/* The step of an end leads further than any other one. */
	return left >= 0 || left <= STEP_END + 63;
}

/* The next MCUs of a row in a scan with first coefficients, for all sampling factors and
 * for samples with 12 bits */
STEP int
plain_row(const JpegReader *r, Scan *s, int stop)
PROMISE(needs(object(r, sizeof(*r))) PLAIN_ROW(s, stop))
{
	uint32_t sums[4];
	memcpy(sums, s->last_dc, sizeof(sums));
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int most = r->depth == 8 ? MOST_DC : 15, parts = s->parts;
	int x = s->x;
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, whole(sums), whole(s->coefficients))
		keeps(IN_ROW(s, x, stop, in))
		lessens(stop - x)
	)
		for (int k = 0; k < parts; k++)
		LOOP(
			writes(k, in, whole(sums), whole(s->coefficients))
			keeps(k >= 0 && k <= parts && LOOKED(s->bits.bytes, &in, k * MOST_LOOKUPS))
			lessens(parts - k)
		)
			if (!plain_block(s, k, &in, sums, part_block(s, &s->part[k], x), most))
				return 422;
	keep_cursor(&s->bits, &in);
	memcpy(s->last_dc, sums, sizeof(sums));
	s->x = x;
	return 0;
}

/* ---- Lossless files (T.81, annex H) ----
 *
 * Here a sample takes the place of a block, and there is no transform. The file has its
 * difference to a prediction from the samples on its left, above and between them. */

/* The largest sample */
INLINE uint32_t
largest_sample(const JpegReader *r)
{
	return (2u << (((uint32_t) r->depth - 1) & 15)) - 1;
}

INLINE int
predict(int predictor, int left, int above, int between)
{
	switch (predictor) {
	case 1:
		return left;
	case 2:
		return above;
	case 3:
		return between;
	case 4:
		return left + above - between;
	case 5:
		return left + ((above - between) >> 1);
	case 6:
		return above + ((left - between) >> 1);
	default:
		return (left + above) >> 1;
	}
}

/* Where the row of samples above the current one of a part is. For the first one in
 * memory, that is the last one, which is still there from the time before. */
INLINE const uint16_t *
row_above(const JpegReader *r, const Scan *s, const Part *p)
{
	const Component *const c = &r->component[p->component];
	const size_t last = c->begin + ((size_t) r->band * c->v - 1) * p->row_bytes;
	const size_t at = p->row >= c->begin + p->row_bytes ? p->row - p->row_bytes : last;
	return (const uint16_t *) (s->coefficients + (at <= s->room - p->row_bytes ? at : 0));
}

/* The first sample in a restart interval has no neighbors. */
INLINE int
predicted_sample(int predictor, const uint16_t *row, const uint16_t *above, int x, int middle)
{
	if (above)
		return x ? predict(predictor, row[x - 1], above[x], above[x - 1]) : above[0];
	return x ? row[x - 1] : middle;
}

/* Read a sample of part k, which has the place x in its row. above: the row in front of
 * it, or NULL if there is none since the last restart marker */
INLINE int
lossless_sample(const Scan *s, int k, Cursor *in, const uint16_t *above, int x, int middle)
PROMISE(
	RARE_PART(s, k) SCAN_INPUT(s) SCAN_OUTPUT(s)
	needs(x >= 0 && x < s->part[k].stride && middle >= 0 && middle <= 1 << 15)
	needs(above == NULL || within((uint16_t *) s->coefficients, above, (uint16_t *) (s->coefficients + (s->room - s->part[k].row_bytes))))
	needs(object(in, sizeof(*in)) && within(s->bits.bytes + 8, in->at, s->bits.bytes + INPUT_TOP))
	writes(*in, whole(s->coefficients))
	gives(within(s->bits.bytes, in->at, before(in->at)))
	gives(POSITION(s->bits.bytes, in->at, in->count) >= POSITION(s->bits.bytes, before(in->at), before(in->count)) - MOST_DROPPED)
)
{
	const Part *const p = &s->part[k];
	uint16_t *const row = (uint16_t *) row_of(s, p);
	int change = 0;
	refill(in);
	if (!any_difference(&s->codes[p->dc], in, 16, &change))
		return 0;
	row[x] = predicted_sample(s->predictor, row, above, x, middle) + change;
	return 1;
}

/* The next MCUs of a row in a lossless file
 * Proof: unwind lossless_row.0:11 */
STEP int
lossless_row(const JpegReader *r, Scan *s, int stop)
PROMISE(needs(object(r, sizeof(*r)) && r->depth >= 1 && r->depth <= 16) PLAIN_ROW(s, stop) writes(s->fresh))
{
	Cursor in = cursor_of(&s->bits);
	const uint8_t *const floor = s->bits.bytes + s->bits.floor;
	const int middle = 1 << r->depth >> 1 >> (s->shift & 15), parts = s->parts;
	const uint16_t *above[MOST_PARTS];
	for (int k = 0; k < parts; k++)
		above[k] = s->fresh && !s->part[k].y ? NULL : row_above(r, s, &s->part[k]);
	int x = s->x;
	for (; x < stop && in.at >= floor; x++)
	LOOP(
		writes(x, in, whole(s->coefficients))
		keeps(IN_ROW(s, x, stop, in))
		lessens(stop - x)
	)
		for (int k = 0; k < parts; k++)
		LOOP(
			writes(k, in, whole(s->coefficients))
			keeps(k >= 0 && k <= parts && LOOKED(s->bits.bytes, &in, k))
			lessens(parts - k)
		)
			if (!lossless_sample(s, k, &in, above[k], x * s->part[k].step + s->part[k].x, middle))
				return 422;
	keep_cursor(&s->bits, &in);
	s->fresh &= x < s->across;
	s->x = x;
	return 0;
}

/* ---- Arithmetic coding (T.81, annex D) ----
 *
 * A file is a list of decisions between 0 and 1. Each has a place which remembers how
 * likely both were until now: which one is more likely in bit 7, and below it the number
 * of an entry here. That has the probability of the less likely one, and the next numbers
 * after each of them. Bit 7 of the first one changes which is more likely (table D.3). */
enum { EVEN = 113 };
#define HALF { 0x5a1d, EVEN, EVEN }
static const struct { uint16_t less; uint8_t after_less, after_more; } rates[128] = {
	{ 0x5a1d, 129, 1 }, { 0x2586, 14, 2 }, { 0x1114, 16, 3 }, { 0x080b, 18, 4 }, { 0x03d8, 20, 5 },
	{ 0x01da, 23, 6 }, { 0x00e5, 25, 7 }, { 0x006f, 28, 8 }, { 0x0036, 30, 9 }, { 0x001a, 33, 10 },
	{ 0x000d, 35, 11 }, { 0x0006, 9, 12 }, { 0x0003, 10, 13 }, { 0x0001, 12, 13 }, { 0x5a7f, 143, 15 },
	{ 0x3f25, 36, 16 }, { 0x2cf2, 38, 17 }, { 0x207c, 39, 18 }, { 0x17b9, 40, 19 }, { 0x1182, 42, 20 },
	{ 0x0cef, 43, 21 }, { 0x09a1, 45, 22 }, { 0x072f, 46, 23 }, { 0x055c, 48, 24 }, { 0x0406, 49, 25 },
	{ 0x0303, 51, 26 }, { 0x0240, 52, 27 }, { 0x01b1, 54, 28 }, { 0x0144, 56, 29 }, { 0x00f5, 57, 30 },
	{ 0x00b7, 59, 31 }, { 0x008a, 60, 32 }, { 0x0068, 62, 33 }, { 0x004e, 63, 34 }, { 0x003b, 32, 35 },
	{ 0x002c, 33, 9 }, { 0x5ae1, 165, 37 }, { 0x484c, 64, 38 }, { 0x3a0d, 65, 39 }, { 0x2ef1, 67, 40 },
	{ 0x261f, 68, 41 }, { 0x1f33, 69, 42 }, { 0x19a8, 70, 43 }, { 0x1518, 72, 44 }, { 0x1177, 73, 45 },
	{ 0x0e74, 74, 46 }, { 0x0bfb, 75, 47 }, { 0x09f8, 77, 48 }, { 0x0861, 78, 49 }, { 0x0706, 79, 50 },
	{ 0x05cd, 48, 51 }, { 0x04de, 50, 52 }, { 0x040f, 50, 53 }, { 0x0363, 51, 54 }, { 0x02d4, 52, 55 },
	{ 0x025c, 53, 56 }, { 0x01f8, 54, 57 }, { 0x01a4, 55, 58 }, { 0x0160, 56, 59 }, { 0x0125, 57, 60 },
	{ 0x00f6, 58, 61 }, { 0x00cb, 59, 62 }, { 0x00ab, 61, 63 }, { 0x008f, 61, 32 }, { 0x5b12, 193, 65 },
	{ 0x4d04, 80, 66 }, { 0x412c, 81, 67 }, { 0x37d8, 82, 68 }, { 0x2fe8, 83, 69 }, { 0x293c, 84, 70 },
	{ 0x2379, 86, 71 }, { 0x1edf, 87, 72 }, { 0x1aa9, 87, 73 }, { 0x174e, 72, 74 }, { 0x1424, 72, 75 },
	{ 0x119c, 74, 76 }, { 0x0f6b, 74, 77 }, { 0x0d51, 75, 78 }, { 0x0bb6, 77, 79 }, { 0x0a40, 77, 48 },
	{ 0x5832, 208, 81 }, { 0x4d1c, 88, 82 }, { 0x438e, 89, 83 }, { 0x3bdd, 90, 84 }, { 0x34ee, 91, 85 },
	{ 0x2eae, 92, 86 }, { 0x299a, 93, 87 }, { 0x2516, 86, 71 }, { 0x5570, 216, 89 }, { 0x4ca9, 95, 90 },
	{ 0x44d9, 96, 91 }, { 0x3e22, 97, 92 }, { 0x3824, 99, 93 }, { 0x32b4, 99, 94 }, { 0x2e17, 93, 86 },
	{ 0x56a8, 223, 96 }, { 0x4f46, 101, 97 }, { 0x47e5, 102, 98 }, { 0x41cf, 103, 99 }, { 0x3c3d, 104, 100 },
	{ 0x375e, 99, 93 }, { 0x5231, 105, 102 }, { 0x4c0f, 106, 103 }, { 0x4639, 107, 104 }, { 0x415e, 103, 99 },
	{ 0x5627, 233, 106 }, { 0x50e7, 108, 107 }, { 0x4b85, 109, 103 }, { 0x5597, 110, 109 }, { 0x504f, 111, 107 },
	{ 0x5a10, 238, 111 }, { 0x5522, 112, 109 }, { 0x59eb, 240, 111 },
	/* This one always means one half. (Others don't exist.) */
	HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF, HALF
};

/* Where a decoder is in the data. For the registers, see Arithmetic. */
typedef struct {
	uint32_t code, range;
	int spare;
	const uint8_t *data;
	size_t pos, size;
} Decisions;

/* In promises: what it changes in a scan, */
#define ALL_ARITHMETIC(s) bytes(&(s)->arithmetic, sizeof((s)->arithmetic))
/* and what is always true about it */
#define DECISIONS(in) (object(in, sizeof(*(in))) && object((in)->data, (in)->size) && DECISIONS_FIT(in))
#define DECISIONS_FIT(in) ((in)->pos <= (in)->size && (in)->range >= 1 && (in)->range <= 1 << 16 && (in)->spare >= 0 && (in)->spare <= 7)
#define DECIDES(in) needs(DECISIONS(in)) writes((in)->code, (in)->range, (in)->spare, (in)->pos) gives(DECISIONS_FIT(in))

/* The next byte of the data. There are only zeros behind the marker at its end. */
INLINE int
coded_byte(Decisions *in)
PROMISE(
	needs(object(in, sizeof(*in)) && object(in->data, in->size) && in->pos <= in->size)
	writes(in->pos)
	gives(in->pos <= in->size && returned >= 0 && returned <= 255)
)
{
	size_t at = in->pos;
	if (at == in->size)
		return 0;
	const int value = in->data[at++];
	if (value == 0xff) {
		while (at < in->size && in->data[at] == 0xff)
		COUNTS(at, in->size)
			at++;
		if (at == in->size || in->data[at]) {
			in->pos = at - 1;
			return 0;
		}
		at++;
	}
	in->pos = at;
	return value;
}

/* The places for the bits of a number behind the largest one, and for how many there are */
enum { MORE_PLACES = 29 };

/* The next decision, for this place
 * Proof: unwind decide.0:17 */
static int
decide(Decisions *in, uint8_t *place)
PROMISE(DECIDES(in) needs(object(place, 1)) writes(*place) gives(returned == 0 || returned == 1))
{
	while (in->range < 1 << 15) {
		if (--in->spare < 0) {
			in->code = in->code << 8 | coded_byte(in);
			in->spare = 7;
		}
		in->range <<= 1;
	}
	const uint32_t less = rates[*place & 127].less;
	int likely = *place >> 7, rare = 0;
	in->range -= less;
	const uint32_t top = in->range << in->spare;
	/* The part for the likely one can be smaller than the other one. Then they are
	 * exchanged. */
	if (in->code >= top) {
		in->code -= top;
		rare = in->range >= less;
		in->range = less;
	}
	else if (in->range >= 1 << 15)
		return likely;
	else
		rare = in->range < less;
	*place = (likely << 7) ^ (rare ? rates[*place & 127].after_less : rates[*place & 127].after_more);
	return likely ^ rare;
}

/* A number from 1 on (figures F.23 and F.24). at: the place for its size. more: the first one
 * for the rest of it, if it's larger than 1, or than 2 for the `others`. Returns 0 if it is
 * too large. */
static int
decide_number(Decisions *in, uint8_t *places, int at, int more, int others)
PROMISE(
	DECIDES(in)
	needs(at >= 0 && at < more && more <= 256 - MORE_PLACES && object(places, more + MORE_PLACES) && (others == 0 || others == 1))
	writes(bytes(places, more + MORE_PLACES))
	gives(returned >= 0 && returned <= 1 << 15)
)
{
	uint8_t *const larger = places + more;
	int top = decide(in, places + at), n = 0;
	if (top && others)
		top += decide(in, places + at);
	if (top > others)
		while (decide(in, larger + n))
		LOOP(
			writes(n, top, in->code, in->range, in->spare, in->pos, bytes(places, more + MORE_PLACES))
			keeps(n >= 0 && n <= 14 && top == (1 + others) << n && top < 1 << 15 && DECISIONS_FIT(in))
			lessens(15 - n)
		)
		{
			top <<= 1;
			if (top == 1 << 15)
				return 0;
			n++;
		}
	int value = top;
	while (top >>= 1)
	LOOP(
		writes(top, value, in->code, in->range, in->spare, in->pos, bytes(places, more + MORE_PLACES))
		keeps(top >= 0 && top < 1 << 15 && value >= 0 && value < 1 << 15 && DECISIONS_FIT(in))
		lessens(top)
	)
		if (decide(in, larger + n + 14))
			value |= top;
	return value + 1;
}

enum { BAD_CHANGE = 32769 };
/* Prove each choice of the statistics separately. */
#ifndef CHANGE_GROUP
#define CHANGE_GROUP (above < 0 ? 0 : above < 3 ? 1 : 2)
#endif

/* The first coefficient (F.1.4.4.1) and lossless samples (H.1.2.3) both
 * send a signed difference. The last difference to the left and, in a
 * lossless scan, above, select the statistics. The five categories in
 * change[] are zero, small positive, small negative, large positive and
 * large negative.
 * Proof: cases CHANGE_GROUP:3 */
STEP int
decide_change(Scan *s, Decisions *in, int k, int left, int above)
PROMISE(
	DECIDES(in) RARE_PART(s, k)
	needs(left >= 0 && left <= 4 && above >= -1 && above <= 4)
	needs(CHANGE_GROUP == (above < 0 ? 0 : above < 3 ? 1 : 2))
	writes(ALL_ARITHMETIC(s))
	gives(returned >= -32768 && returned <= BAD_CHANGE)
)
{
	Arithmetic *const a = &s->arithmetic;
	const Part *const p = &s->part[k];
	uint8_t *const places = CHANGE_GROUP == 0 ? a->averages[p->dc] : a->others[p->dc];
	uint8_t *const last = &a->change[p->component];
	const int at = 4 * left + (CHANGE_GROUP == 0 ? 0 : 20 * above);
	*last = 0;
	if (!decide(in, places + at))
		return 0;
	const int negative = decide(in, places + at + 1);
	const int more = CHANGE_GROUP == 0 ? 20 : CHANGE_GROUP == 1 ? 100 : 129;
	const int change = decide_number(in, places, at + 2 + negative, more, 0);
	if (!change)
		return BAD_CHANGE;
	if (change > 1 << (a->most[p->dc] & 15))
		*last = 3 + negative;
	else if (change > 1 << (a->least[p->dc] & 15) >> 1)
		*last = 1 + negative;
	return negative ? -change : change;
}

static int
decide_average(Scan *s, Decisions *in, int k)
PROMISE(
	DECIDES(in) RARE_PART(s, k)
	writes(ALL_ARITHMETIC(s), bytes(s->last_dc, sizeof(s->last_dc)))
)
{
	const int i = s->part[k].component, last = s->arithmetic.change[i];
	const int change = decide_change(s, in, k, last <= 4 ? last : 0, -1);
	if (change == BAD_CHANGE)
		return 0;
	s->last_dc[i] += change;
	return 1;
}

/* The places for the coefficient with this index, among those for the same component: does
 * the block end here, isn't it zero, and its size. One for its sign isn't necessary. */
INLINE uint8_t *
places_for(uint8_t *places, int index)
{
	return places + 3 * (index - 1);
}

/* In promises: the places for these coefficients of a block, which has a size of `scale` */
enum { OTHER_PLACES = sizeof(((Arithmetic *) 0)->others[0]) };
#define OTHERS_OF(places, block, scale, first, last, low) \
	needs((first) >= 0 && (first) <= 63 && (last) >= 0 && (last) <= 63 && (low) >= 0 && (low) <= 13 && (scale) >= 0 && (scale) <= 3) \
	needs(object(places, OTHER_PLACES) && object(block, BLOCK_BYTES(scale))) \
	writes(bytes(places, OTHER_PLACES), bytes(block, BLOCK_BYTES(scale)))

/* The other coefficients of a block, from `first` or 1 up to `last`. Those behind `limit`
 * have other chances. low: the bits that come later. Returns the set of those which are not
 * zero, or 1 if something is wrong. */
static uint64_t
decide_others(Decisions *in, uint8_t *chances, int limit, int16_t *block, int scale, int first, int last, int low)
PROMISE(DECIDES(in) OTHERS_OF(chances, block, scale, first, last, low))
{
	uint8_t even = EVEN;
	uint64_t set = 0;
	for (int k = larger(1, first); k <= last; k++)
	LOOP(
		writes(k, set, even, in->code, in->range, in->spare, in->pos, bytes(chances, OTHER_PLACES), bytes(block, BLOCK_BYTES(scale)))
		keeps(k >= 1 && k <= 64 && DECISIONS_FIT(in))
		lessens(64 - k)
	)
	{
		if (decide(in, places_for(chances, k)))
			break;
		while (!decide(in, places_for(chances, k) + 1))
		LOOP(
			writes(k, in->code, in->range, in->spare, in->pos, bytes(chances, OTHER_PLACES))
			keeps(k >= entered(k) && k <= last && DECISIONS_FIT(in))
			lessens(64 - k)
		)
			if (++k > last)
				return 1;
		const int negative = decide(in, &even);
		const int value = decide_number(in, places_for(chances, 1), 3 * k - 1, k <= limit ? 189 : 217, 1);
		if (!value)
			return 1;
		store(block, scale, PLACES_OF(scale), FOLLOWING(k), (negative ? -value : value) * (1 << low));
		set |= (uint64_t) 1 << k;
	}
	return set;
}

/* Another bit of the coefficients in a progressive scan (G.1.3.3). known: which of them are not
 * zero yet. Returns the set of the new ones, or 1 if something is wrong. */
static uint64_t
decide_bits(Decisions *in, uint8_t *chances, int16_t *block, int scale, uint64_t known, int first, int last, int low)
PROMISE(DECIDES(in) OTHERS_OF(chances, block, scale, first, last, low) needs(first >= 1))
{
	const int one = 1 << low;
	known &= ((uint64_t) 2 << last) - 2;
	/* The block can't end in front of one that is known. */
	const int least = known ? 63 - __builtin_clzll(known) : 0;
	uint8_t even = EVEN;
	uint64_t new = 0;
	for (int k = first; k <= last; k++)
	LOOP(
		writes(k, new, even, in->code, in->range, in->spare, in->pos, bytes(chances, OTHER_PLACES), bytes(block, BLOCK_BYTES(scale)))
		keeps(k >= 1 && k <= 64 && DECISIONS_FIT(in))
		lessens(64 - k)
	)
	{
		if (k > least && decide(in, places_for(chances, k)))
			break;
		while (!(known >> k & 1) && !decide(in, places_for(chances, k) + 1))
		LOOP(
			writes(k, in->code, in->range, in->spare, in->pos, bytes(chances, OTHER_PLACES))
			keeps(k >= entered(k) && k <= last && DECISIONS_FIT(in))
			lessens(64 - k)
		)
			if (++k > last)
				return 1;
		int16_t *const at = place_in(block, scale, PLACES_OF(scale), FOLLOWING(k));
		if (known >> k & 1) {
			if (decide(in, places_for(chances, k) + 2))
				*at += *at < 0 ? -one : one;
		}
		else {
			*at = decide(in, &even) ? -one : one;
			new |= (uint64_t) 1 << k;
		}
	}
	return new;
}

/* What a scan has of the block of part k in MCU x. Returns 0 if something is wrong. Proof: no-tables */
static int
decide_block(Scan *s, Decisions *in, int k, int x)
PROMISE(
	DECIDES(in)
	RARE_PART(s, k) SCAN_OUTPUT(s)
	needs(x >= 0 && x < s->across)
	writes(ALL_ARITHMETIC(s), bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients))
)
{
	const Part *const p = &s->part[k];
	int16_t *const block = part_block(s, p, x);
	uint8_t *const places = s->arithmetic.others[p->ac - AC];
	const int limit = s->arithmetic.low[p->ac - AC];
	if (s->first) {
		uint64_t *const found = found_in(s, p) + x;
		const int16_t average = *block;
		const uint64_t set = s->high ? decide_bits(in, places, block, p->scale, *found, s->first, s->last, s->low) :
			decide_others(in, places, limit, block, p->scale, s->first, s->last, s->low);
		*block = average;
		*found |= set & ~(uint64_t) 1;
		return set != 1;
	}
	if (s->high) {
		uint8_t even = EVEN;
		*block += decide(in, &even) << s->low;
		return 1;
	}
	if (!decide_average(s, in, k))
		return 0;
	const uint64_t set = s->last ? decide_others(in, places, limit, block, p->scale, 0, s->last, s->low) : 0;
	*block = s->last_dc[p->component] << s->low;
	return set != 1;
}

/* Begin behind a header or a restart marker: nothing is known yet. */
static void
start_decisions(Arithmetic *a, Decisions *in)
PROMISE(
	needs(object(a, sizeof(*a)) && object(in, sizeof(*in)) && object(in->data, in->size) && in->pos <= in->size)
	writes(*a, in->code, in->range, in->spare, in->pos)
	gives(DECISIONS_FIT(in))
)
{
	memset(a->averages, 0, sizeof(a->averages));
	memset(a->others, 0, sizeof(a->others));
	memset(a->change, 0, sizeof(a->change));
	in->code = coded_byte(in) << 8;
	in->code |= coded_byte(in);
	in->range = 1 << 16;
	in->spare = 0;
}

/* H.1.2.3: the two previous differences, to the left and above, choose one of
 * 25 places for a lossless sample. Its size uses one of two further sets. */
static int
decide_sample(const JpegReader *r, Scan *s, Decisions *in, int k, int fresh)
PROMISE(
	DECIDES(in) RARE_PART(s, k) SCAN_OUTPUT(s)
	needs(object(r, sizeof(*r)) && s->x >= 0 && s->x < s->across)
	writes(ALL_ARITHMETIC(s), whole(s->coefficients))
)
{
	const Part *const p = &s->part[k];
	if (p->row_bytes < 3u * p->stride || r->depth < 1 || r->depth > 16)
		return 0;
	const int x = s->x * p->step + p->x;
	const uint16_t *const above = fresh && !p->y ? NULL : row_above(r, s, p);
	uint16_t *const row = (uint16_t *) row_of(s, p);
	uint8_t *const kinds = (uint8_t *) (row + p->stride);
	const int left = x ? kinds[x - 1] : 0, up = above ? ((const uint8_t *) (above + p->stride))[x] : 0;
	if (left > 4 || up > 4)
		return 0;
	const int change = decide_change(s, in, k, left, up);
	if (change == BAD_CHANGE)
		return 0;
	kinds[x] = s->arithmetic.change[p->component];
	const int middle = 1 << r->depth >> 1 >> (s->shift & 15);
	row[x] = predicted_sample(s->predictor, row, above, x, middle) + change;
	return 1;
}

/* The next MCUs of a row in a scan with arithmetic coding. All of the file has to be
 * there. */
static int
arithmetic_row(const JpegReader *r, Scan *s, const Image *img, int stop)
PROMISE(
	needs(object(r, sizeof(*r)))
	RARE_ROW(s, stop)
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && s->pos <= img->len)
	writes(s->x, s->fresh, s->pos, ALL_ARITHMETIC(s), bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients))
	gives(s->pos <= img->len && s->x >= before(s->x) && s->x <= stop && (returned || s->x == stop))
)
{
	Arithmetic *const a = &s->arithmetic;
	Decisions in = { .code = a->code, .range = a->range, .spare = a->spare, .data = img->src, .pos = s->pos, .size = img->len };
	const int fresh = s->fresh;
	if (fresh)
		start_decisions(a, &in);
	s->fresh = 0;
	/* This is always true. */
	if (!DECISIONS_FIT(&in))
		return 422;
	for (; s->x < stop; s->x++)
	LOOP(
		writes(s->x, in.code, in.range, in.spare, in.pos, ALL_ARITHMETIC(s), bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients))
		keeps(s->x >= entered(s->x) && s->x <= stop && DECISIONS_FIT(&in))
		lessens(stop - s->x)
	)
		for (int k = 0; k < s->parts; k++)
		LOOP(
			writes(k, in.code, in.range, in.spare, in.pos, ALL_ARITHMETIC(s), bytes(s->last_dc, sizeof(s->last_dc)), whole(s->coefficients))
			keeps(k >= 0 && k <= s->parts && DECISIONS_FIT(&in))
			lessens(s->parts - k)
		)
			if (!(r->lossless ? decide_sample(r, s, &in, k, fresh) : decide_block(s, &in, k, s->x)))
				return 422;
	a->code = in.code;
	a->range = in.range;
	a->spare = in.spare;
	s->pos = in.pos;
	return 0;
}

/* ---- Pixels ----
 *
 * Here samples have 16 bits, so that they are only rounded once, at the very end. */

/* The samples of a row of blocks. largest: what they can be at most */
static void
deep_row(const Component *c, int lossless, uint32_t largest, const uint8_t *row, uint8_t *out)
PROMISE(
	needs(object(c, sizeof(*c)))
	needs((c->scale >= 0) & (c->scale <= 3) & (c->across >= 1) & (c->across <= c->stride) & (c->stride <= MOST_STRIDE) & !(c->stride & 7))
	needs(c->sample_stride == 2 * (SAMPLES_ACROSS(*c) + SLACK))
	needs(object(row, ROW_BYTES(c->stride, c->scale)) && object(out, c->sample_stride << c->scale))
	writes(whole(out))
)
{
	const int n = 1 << c->scale;
	const int16_t *const in = (const int16_t *) row;
	uint16_t *const samples = (uint16_t *) out;
	if (lossless) {
		/* A component that isn't in any scan has no samples in memory. */
		const int most = c->seen ? largest : 0;
		for (int x = 0; x < c->across; x++)
		COUNTS(x, c->across, whole(out))
			samples[x] = (uint16_t) in[x] << (c->shift & 15) & most;
		return;
	}
	uint16_t steps[64], square[64];
	for (int i = 0; i < n * n; i++)
	COUNTS(i, n * n, whole(steps))
		steps[i] = c->quant[i / n * 8 + i % n];
	for (int x = 0; x < c->across; x++)
	COUNTS(x, c->across, whole(square), whole(out))
	{
		wide_samples(in + (x << (2 * c->scale)), steps, n, n, largest == 255 ? 255 : 4095, square);
		/* Columns and rows are exchanged in both. */
		for (int i = 0; i < n * n; i++)
		COUNTS(i, n * n, whole(out))
			samples[i % n * (c->sample_stride / 2) + n * x + i / n] = square[i];
	}
}

/* The samples of a component for a row of pixels */
typedef struct {
	size_t near, far;              /* where the row is in memory, and the next one for smooth steps */
	uint8_t step;                  /* samples in SAMPLE_SPAN pixels */
	int smooth;                    /* 1 if the ones on both sides count, too */
	int last;                      /* the last column */
	int half;                      /* added to 16 parts of a sample before they are rounded */
} DeepRow;

/* In promises: its samples exist. */
#define DEEP_ROW(d, room) ((d).smooth >= 0 && (d).smooth <= 1 && (d).half >= 7 && (d).half <= 8 && (d).last >= 0 && (d).last < 1 << 14 && \
	(d).near <= (room) && (d).far <= (room) && 2 * (size_t) ((d).last + 1) <= (room) - (d).near && 2 * (size_t) ((d).last + 1) <= (room) - (d).far)

/* Those of component i for row y of the picture, which is in the current row of MCUs. If it
 * has half as many as others in a direction, they are interpolated: three quarters come
 * from the nearest one. All others are repeated. */
static void
find_deep_row(const JpegReader *r, int i, int y, DeepRow *d)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r))
	needs(r->deep == 1 && i >= 0 && i < r->components && y >= 0 && y < MOST_SAMPLES && r->row < r->down && object(d, sizeof(*d)))
	writes(*d)
	gives(DEEP_ROW(*d, r->sample_room))
)
{
	const Component *const c = &r->component[i];
	const uint8_t horizontal = c->horizontal, vertical = c->vertical;
	const int half = SAMPLE_SPAN / 2, smooth = !r->lossless && horizontal >= half && vertical >= half;
	const int wide = smooth && horizontal == half, tall = smooth && vertical == half;
	const int above = r->row * (c->v << c->scale), at = y * vertical / SAMPLE_SPAN - above;
	const size_t near = sample_row(r, c, at + 1) - r->samples;
	size_t far = near;
	if (tall) {
		const int next = at + (y & 1 ? 1 : -1), most = c->height - 1 - above;
		far = sample_row(r, c, (next < most ? next : most) + 1) - r->samples;
	}
	/* One half goes up as often as down, like in enlarge(). */
	*d = (DeepRow) { near, far, horizontal, wide, c->width - 1, wide ? 7 + tall : 7 + (y & 1) };
}

/* The sample for pixel x */
INLINE int
deep_sample(const JpegReader *r, const DeepRow *d, int x)
PROMISE(
	needs(object(r, sizeof(*r)) && r->sample_room >= 1 && object(r->samples, r->sample_room))
	needs(object(d, sizeof(*d)) && DEEP_ROW(*d, r->sample_room) && x >= 0 && x < MOST_SAMPLES)
	writes()
	gives(returned >= 0 && returned < 1 << 16)
)
{
	const uint16_t *const near = (const uint16_t *) (r->samples + d->near), *const far = (const uint16_t *) (r->samples + d->far);
	int k = x * d->step / SAMPLE_SPAN;
	k = k < d->last ? k : d->last;
	if (!d->smooth && near == far)
		return near[k];
	const int odd = x & d->smooth, next = !d->smooth ? k : odd ? k + (k < d->last) : k - (k > 0);
	const uint32_t sum = 9 * near[k] + 3 * near[next] + 3 * far[k] + far[next];
	return (sum + (odd ? 15 - d->half : d->half)) >> 4;
}

/* The nearest one of 256 levels */
INLINE uint32_t
level_of(uint32_t sample, uint32_t most)
{
	return (255 * sample + most / 2) / most;
}

INLINE int
to_level(float v)
{
	return v < 0 ? 0 : v > 255 ? 255 : (int) (v + 0.5f);
}

/* Turn the samples for row y of the picture into pixels.
 * Proof: unwind finish_deep.0:5 */
static void
finish_deep(const JpegReader *r, int y, uint8_t *out)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r))
	needs(r->deep == 1 && y >= 0 && y < MOST_SAMPLES && r->row < r->down && object(out, 4 * r->out_w))
	writes(whole(out))
)
{
	const int most = largest_sample(r), middle = (most + 1) / 2, count = r->components;
	const float unit = 255.f / most;
	const int colors = r->space == YCC || r->space == YCCK;
	/* Adobe's programs write how much light remains. */
	const int flip = r->space == YCCK || !r->adobe ? 255 : 0, flip_black = r->adobe ? 0 : 255;
	DeepRow row[4];
	for (int i = 0; i < 4; i++)
		find_deep_row(r, i < count ? i : 0, y, &row[i]);
	for (int x = 0; x < r->out_w; x++)
	COUNTS(x, r->out_w, whole(out))
	{
		const int a = deep_sample(r, &row[0], x), b = count > 1 ? deep_sample(r, &row[1], x) : a, c = count > 1 ? deep_sample(r, &row[2], x) : a;
		uint32_t red, green, blue;
		if (colors && count > 1) {
			const float light = a * unit, u = (b - middle) * unit, v = (c - middle) * unit;
			red = to_level(light + 1.402f * v);
			green = to_level(light - 0.344136f * u - 0.714136f * v);
			blue = to_level(light + 1.772f * u);
		}
		else {
			red = level_of(a, most);
			green = level_of(b, most);
			blue = level_of(c, most);
		}
		if (count > 3) {
			const uint32_t black = level_of(deep_sample(r, &row[3], x), most) ^ flip_black;
			red = ((red ^ flip) * black + 127) / 255;
			green = ((green ^ flip) * black + 127) / 255;
			blue = ((blue ^ flip) * black + 127) / 255;
		}
		out[4 * x] = blue;
		out[4 * x + 1] = green;
		out[4 * x + 2] = red;
		out[4 * x + 3] = 255;
	}
}
