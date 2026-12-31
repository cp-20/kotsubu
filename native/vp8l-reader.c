/* The data starts with a list of transforms. Some of them have a small picture,
 * with a pixel for each tile of the large one. Then the large picture follows. The
 * transforms turn its pixels into those of the result. */
#define KNOWS_GROUPS
#define INSIDE_VP8L_READER
#include "vp8l-reader.h"
#include <stdlib.h>
#include <string.h>
#include "planned.h"
#include "simd.h"
#include "vp8l-predict.h"

_Static_assert((int) VP8L_MOST_ROWS == (int) MOST_ROWS_TOGETHER, "the transforms get all rows at once");
_Static_assert((int) VP8L_MOST_ROWS % (int) PREDICTED_ROWS == 0, "all calls but the last one need complete groups of rows");

/* ---- The transforms of a file ---- */

INLINE uint32_t
add(uint32_t a, uint32_t b)
{
	return (((a & 0xff00ff00) + (b & 0xff00ff00)) & 0xff00ff00) | (((a & 0x00ff00ff) + (b & 0x00ff00ff)) & 0x00ff00ff);
}

/* Make what a transform needs from the pixels of its small picture, which belong to it
 * then. NULL if there is not enough memory. */
/* Proof: any-loads */
static void *
keep_modes(uint32_t *pixels, uint32_t count)
PROMISE(
	needs(count >= 1 && count <= 1 << 25 && object(pixels, 4 * count))
	writes(whole(pixels))
	gives(points(returned, (void *) pixels))
)
{
	/* They take the place of the pixels. */
	uint8_t *const modes = (uint8_t *) pixels;
	for (uint32_t i = 0; i < count; i++)
	COUNTS(i, count, whole(modes))
	{
		const int mode = any_at(&pixels[i]) >> 8 & 15;
		modes[i] = mode < 14 ? mode : 0;
	}
	return modes;
}

/* Proof: any-loads */
static void *
keep_factors(uint32_t *pixels, uint32_t count)
PROMISE(
	needs(count >= 1 && count <= 1 << 25 && object(pixels, 4 * count))
	writes(heap)
	frees(pixels)
	gives(returned == NULL ? heap_can_fail : object(returned, sizeof(CrossColor) * count))
)
{
	CrossColor *const factors = malloc(count * sizeof(*factors));
	if (factors)
		for (uint32_t i = 0; i < count; i++)
		COUNTS(i, count, whole(factors))
			factors[i] = cross_color(any_at(&pixels[i]));
	free(pixels);
	return factors;
}

/* Proof: any-loads */
static void *
keep_table(uint32_t *pixels, uint32_t count)
PROMISE(
	needs(count >= 1 && count <= 256 && object(pixels, 4 * count))
	writes(heap)
	frees(pixels)
	gives(returned == NULL ? heap_can_fail : object(returned, 1024))
)
{
	/* Each color is the difference to the one before. */
	uint32_t *const colors = calloc(256, sizeof(*colors));
	uint32_t last = 0;
	if (colors)
		for (uint32_t i = 0; i < count; i++)
		COUNTS(i, count, last, whole(colors))
			colors[i] = last = add(any_at(&pixels[i]), last);
	free(pixels);
	return colors;
}

/* Read what belongs to a transform. The rows get shorter if it joins pixels. Returns 0,
 * 413 or 422. */
static int
open_transform(Vp8lBits *b, Transform *t, int *w, int h)
PROMISE(
	needs(object(b, sizeof(Vp8lBits)) && BITS_RIGHT(b) && object(t, sizeof(Transform)) && (int) t->kind >= PREDICTOR && t->kind < TRANSFORMS)
	needs(object(w, sizeof(int)) && *w >= 1 && *w <= VP8L_MOST_SIDE && h >= 1 && h <= VP8L_MOST_SIDE)
	writes(b->at, *w, t->w, t->shift, t->across, pointer(t->data), heap GROUPS_NOTE)
	gives(returned == 0 || (returned == 413 && heap_can_fail) || returned == 422)
	gives(t->w == before(*w) && *w == (!returned && t->kind == COLOR_TABLE ? NUMBERS_SIZE(t->w, t->shift) : *w) && *w >= 1 && *w <= before(*w))
	gives(returned || t->kind == COLOR_TABLE || *w == before(*w))
	gives(returned || TRANSFORM_NUMBERS(t, VP8L_MOST_SIDE, h))
	gives(returned ? missing(t->data) : TRANSFORM_DATA(t, h))
)
{
	t->w = *w;
	t->shift = t->across = 0;
	t->data = NULL;
	if (t->kind == SUBTRACT_GREEN)
		return 0;
	int across, down = 1;
	if (t->kind == COLOR_TABLE) {
		across = 1 + take_bits(b, 8);
		t->shift = across > 16 ? 0 : across > 4 ? 1 : across > 2 ? 2 : 3;
		*w = NUMBERS_SIZE(*w, t->shift);
	}
	else {
		t->shift = 2 + take_bits(b, 3);
		across = (*w + (1 << t->shift) - 1) >> t->shift;
		down = (h + (1 << t->shift) - 1) >> t->shift;
	}
	t->across = across;
	int status;
	uint32_t *const pixels = read_small_picture(b, across, down, &status);
	if (status)
		return status;
	const uint32_t count = product(down, across);
	t->data = t->kind == PREDICTOR ? keep_modes(pixels, count) : t->kind == CROSS_COLOR ? keep_factors(pixels, count) : keep_table(pixels, count);
	return t->data ? 0 : 413;
}

/* ---- Rows ---- */

/* The rows from y on have tiles, because those of the whole picture have some. This does
 * nothing. */
static inline void
tile_facts(const Transform *t, int y, int count, int h)
PROMISE(
	needs(object(t, sizeof(Transform)) && t->shift >= 2 && t->shift <= 9 && t->across >= 1 && t->across <= 1 << 12)
	needs(y >= 0 && count >= 1 && h <= VP8L_MOST_SIDE && count <= h && y <= h - count)
	writes()
	gives(PRODUCT(TILE_LINES(y, count, t->shift), t->across) <= TRANSFORM_TILES(t, h))
)
{
	inside(0, TILE_LINES(y, count, t->shift), TILE_LINES(0, h, t->shift), t->across);
}

/* The tiles of a transform for these rows */
INLINE CrossTiles
cross_tiles(const Transform *t, int y, int count, int h)
{
	tile_facts(t, y, count, h);
	return (CrossTiles) { t->data, t->across, t->shift };
}

/* In promises: the next rows of the result have their places. */
#define NEXT_ROWS(r, count) \
	needs(object(r, sizeof(Vp8lReader)) && VP8L_SIZES_RIGHT(r) && (count) >= 1 && (count) <= VP8L_MOST_ROWS && (r)->y <= (r)->h - (count) && \
		((r)->alone ? (r)->y % 4 == 0 : (r)->y % VP8L_MOST_ROWS == 0)) \
	needs(object((r)->rows, (1 + VP8L_MOST_ROWS) * (r)->stride))

/* What rows without gaps mean for the transforms, which count to the last one. This does
 * nothing. */
/* Proof: products */
static inline void
row_facts(uint32_t count, uint32_t w)
PROMISE(
	needs(count >= 1 && count <= VP8L_MOST_ROWS && w >= 1 && w <= VP8L_MOST_SIDE)
	writes()
	gives(PRODUCT(count - 1, w) + w == PRODUCT(count, w) && PRODUCT(count - 1, w) <= 1 << 26 && PRODUCT(count, w) <= 1 << 26)
	gives(PRODUCT(count - 1, 4 * w) + 4 * w == 4 * PRODUCT(count, w) && PRODUCT(count - 1, 4 * w) <= 1 << 28)
)
{
	(void) count, (void) w;
}

/* Take the next rows of the large picture, and undo the last transforms if this can happen
 * in the same loop. Returns how many are left. The bytes can be negated then. */
static int
take_picture(const Vp8lReader *r, int place, int count, int *negated)
PROMISE(
	NEXT_ROWS(r, count)
	needs(object(r->main, sizeof(Vp8lPicture)) && PICTURE_SIDES(r->main) && r->main->h == r->h && r->main->w <= r->w)
	needs(r->main->room <= 1 << 26 && !!r->main->narrow == (r->main->style == ONLY_GREEN) && ROWS_AT(r->main, place, count))
	needs(object(r->main->pixels, PIXEL_BYTES(r->main) + BYTES_BEHIND) && object(negated, sizeof(int)))
	TRANSFORM_RIGHT(needs, r, 0, 1)
	TRANSFORM_RIGHT(needs, r, 1, 1)
	TRANSFORM_RIGHT(needs, r, 2, 1)
	TRANSFORM_RIGHT(needs, r, 3, 1)
	writes(*negated, whole(r->rows))
	gives(returned >= 0 && returned <= r->count)
)
{
	const Vp8lPicture *const p = r->main;
	const uint8_t *const pixels = p->pixels + place;
	const Transform *const all = r->transforms;
	uint8_t *const rows = r->rows + r->stride;
	int k = r->count;
	*negated = 0;
	row_facts(count, p->w);
	if (has_green(p)) {
		if (k && all[k - 1].kind == COLOR_TABLE) {
			k--;
			look_up_colors(rows, r->stride, pixels, p->w, all[k].w, count, all[k].data, all[k].shift);
		}
		else
			take_green(rows, r->stride, pixels, p->w, p->w, count, p->constant);
		return k;
	}
	CrossTiles cross;
	const int crossed = k && all[k - 1].kind == CROSS_COLOR;
	if (crossed)
		cross = cross_tiles(&all[--k], r->y, count, r->h);
	Last last = NO_CHANGE;
	if (k && all[k - 1].kind == PREDICTOR) {
		last = NEGATE;
		*negated = 1;
	}
	else if (k && all[k - 1].kind == SUBTRACT_GREEN) {
		last = ADD_GREEN;
		k--;
	}
	take_colors(rows, r->stride, pixels, 4 * (size_t) p->w, p->w, r->y, count, crossed ? &cross : NULL, p->style == WHOLE_COLORS, last);
	return k;
}

/* The rows have numbers of colors. These move to the end of each row, and the colors don't
 * overtake them. */
static void
undo_table(const Vp8lReader *r, int k, int count)
PROMISE(
	NEXT_ROWS(r, count)
	needs(k >= 0 && k < TRANSFORMS && r->transforms[k].kind == COLOR_TABLE && TRANSFORM_NUMBERS(&r->transforms[k], r->w, r->h))
	needs(object(r->transforms[k].data, 1024))
	writes(whole(r->rows))
)
{
	const Transform *const t = &r->transforms[k];
	const int w = NUMBERS_SIZE(t->w, t->shift);
	for (int i = 0; i < count; i++)
	COUNTS(i, count, whole(r->rows))
	{
		uint8_t *const row = r->rows + r->stride + start_of_row(i, r->stride), *const numbers = row + r->stride - 16 - w;
		keep_green(row, w);
		memmove(numbers, row, w);
		look_up_colors(row, r->stride, numbers, 0, t->w, 1, t->data, t->shift);
	}
}

/* Undo the transform k. The bytes can be `negated` before. Those behind a predictor are
 * inverted, and there is only one. Returns if the bytes are inverted then. */
static int
undo_transform(const Vp8lReader *r, int k, int count, int negated, int inverted)
PROMISE(
	NEXT_ROWS(r, count)
	needs(k >= 0 && k < TRANSFORMS && TRANSFORM_NUMBERS(&r->transforms[k], r->w, r->h))
	needs(TRANSFORM_DATA(&r->transforms[k], r->h) && (!r->alone || r->transforms[k].kind != PREDICTOR))
	writes(whole(r->rows))
)
{
	const Transform *const t = &r->transforms[k];
	uint8_t *const rows = r->rows + r->stride;
	if (t->kind == PREDICTOR) {
		if (!negated)
			subtract_colors(rows, r->stride, t->w, count, 0);
		tile_facts(t, r->y, count, r->h);
		undo_predictions(r->rows, r->stride, t->w, r->y, count, t->data, t->across, t->shift);
		if (count > PREDICTED_ROWS)
			undo_predictions(r->rows + PREDICTED_ROWS * r->stride, r->stride, t->w, r->y + PREDICTED_ROWS, count - PREDICTED_ROWS, t->data, t->across, t->shift);
		memcpy(r->rows, r->rows + start_of_row(count - 1, r->stride) + r->stride, 4 * (size_t) t->w);
		return 1;
	}
	if (t->kind == SUBTRACT_GREEN) {
		add_green(rows, r->stride, t->w, count, inverted);
		return 0;
	}
	if (inverted)
		subtract_colors(rows, r->stride, t->w, count, 255);
	if (t->kind == CROSS_COLOR) {
		const CrossTiles cross = cross_tiles(t, r->y, count, r->h);
		take_colors(rows, r->stride, rows, r->stride, t->w, r->y, count, &cross, 0, NO_CHANGE);
	}
	else
		undo_table(r, k, count);
	return 0;
}

/* Make the next rows of the result from those of the large picture. */
/* Proof: unwind undo_transforms.0:5 */
static void
undo_transforms(const Vp8lReader *r, int place, int count)
PROMISE(
	NEXT_ROWS(r, count)
	needs(object(r->main, sizeof(Vp8lPicture)) && PICTURE_SIDES(r->main) && r->main->h == r->h && r->main->w <= r->w)
	needs(r->main->room <= 1 << 26 && !!r->main->narrow == (r->main->style == ONLY_GREEN) && ROWS_AT(r->main, place, count))
	needs(object(r->main->pixels, PIXEL_BYTES(r->main) + BYTES_BEHIND))
	TRANSFORM_RIGHT(needs, r, 0, 1)
	TRANSFORM_RIGHT(needs, r, 1, 1)
	TRANSFORM_RIGHT(needs, r, 2, 1)
	TRANSFORM_RIGHT(needs, r, 3, 1)
	writes(whole(r->rows))
)
{
	/* The predictions want negated differences, and return inverted colors. Each
	 * loop can do this together with the transform next to it. */
	int negated, inverted = 0;
	for (int k = take_picture(r, place, count, &negated); k > 0; k--)
		inverted = undo_transform(r, k - 1, count, negated, inverted);
	uint8_t *const rows = r->rows + r->stride;
	if (inverted)
		subtract_colors(rows, r->stride, r->w, count, 255);
	for (int i = 0; r->kind == VP8L_GREEN && i < count; i++)
	COUNTS(i, count, whole(r->rows))
		keep_green(rows + start_of_row(i, r->stride), r->w);
}

/* ---- Opaque pictures ---- */

/* In promises: any literal, as two groups of four bits, and any number of a color in one of them */
anything(any_low);
anything(any_high);
anything(any_part);
#define ANY_LITERAL (any_high << 4 | any_low)
#define IS_LITERAL (any_low >= 0 && any_low < 16 && any_high >= 0 && any_high < 16)
#define PARTS_IN_HALF(t) (1 << (t)->shift >> 1)
#define ALPHA_OF(t, number) (((const uint32_t *) (t)->data)[(number) & ((1 << (8 >> (t)->shift)) - 1)] >> 24)
#define HALF_OPAQUE(t, half) (any_part < 0 || any_part >= PARTS_IN_HALF(t) || ALPHA_OF(t, (half) >> any_part * (8 >> (t)->shift)) == 255)

/* The numbers of up to 16 colors share a byte. Which groups of four bits have only those of opaque colors? There is a bit
 * for each group. */
/* Proof: unwind opaque_halves.0:5 opaque_halves.1:17 */
static uint32_t
opaque_halves(const Transform *t)
PROMISE(
	needs(object(t, sizeof(Transform)) && t->shift >= 1 && t->shift <= 3 && object(t->data, 1024))
	writes()
	gives(any_low < 0 || any_low >= 16 || !(returned >> any_low & 1) || HALF_OPAQUE(t, any_low))
	gives(any_high < 0 || any_high >= 16 || !(returned >> any_high & 1) || HALF_OPAQUE(t, any_high))
)
{
	const uint32_t *const colors = t->data;
	const int bits = 8 >> t->shift;
	uint32_t halves = 0;
	for (int i = 0; i < 16; i++) {
		int all = 1;
		for (int k = 0; k < 4; k += bits)
			all &= colors[i >> k & ((1 << bits) - 1)] >> 24 == 255;
		halves |= (uint32_t) all << i;
	}
	return halves;
}

/* In promises: the kinds of transforms, and whether any literal always makes opaque pixels */
#define KIND_KNOWN(r, i) ((i) >= (r)->count || ((int) (r)->transforms[i].kind >= PREDICTOR && (r)->transforms[i].kind < TRANSFORMS))
#define IS_KIND(r, i, k) ((i) < (r)->count && (r)->transforms[i].kind == (k))
#define HAS_KIND(r, k) (IS_KIND(r, 0, k) || IS_KIND(r, 1, k) || IS_KIND(r, 2, k) || IS_KIND(r, 3, k))
#define ONLY_TABLE(r) ((r)->count == 1 && IS_KIND(r, 0, COLOR_TABLE))
#define ALWAYS_OPAQUE(r) (!HAS_KIND(r, COLOR_TABLE) ? ANY_LITERAL == (HAS_KIND(r, PREDICTOR) ? 0 : 255) : ONLY_TABLE(r) && \
	((r)->transforms[0].shift ? HALF_OPAQUE(&(r)->transforms[0], any_low) && HALF_OPAQUE(&(r)->transforms[0], any_high) : \
		ALPHA_OF(&(r)->transforms[0], ANY_LITERAL) == 255))

/* Find the literals that make opaque pixels, whatever the others are. A prediction from opaque pixels is opaque, and so is
 * the one of the first pixel. So nothing may be added to its alpha then. The other transforms for colors don't
 * change it. If there is a table, only its colors matter. Behind its end they are transparent.
 *
 * Spec/Vp8lOpaque.lean proves that this is enough. */
/* Proof: unwind find_opaque.0:5 */
static void
find_opaque(const Vp8lReader *r, OpaqueLiterals *opaque)
PROMISE(
	needs(object(r, sizeof(Vp8lReader)) && r->count >= 0 && r->count <= TRANSFORMS && object(opaque, sizeof(*opaque)))
	needs(KIND_KNOWN(r, 0) && KIND_KNOWN(r, 1) && KIND_KNOWN(r, 2) && KIND_KNOWN(r, 3))
	needs(!ONLY_TABLE(r) || (r->transforms[0].shift >= 0 && r->transforms[0].shift <= 3 && object(r->transforms[0].data, 1024)))
	writes(*opaque)
	gives(OPAQUE_CODE(opaque) && opaque->code == (HAS_KIND(r, COLOR_TABLE) ? GREEN : ALPHA))
	gives(!IS_LITERAL || !opaque->there[ANY_LITERAL] || ALWAYS_OPAQUE(r))
)
{
	int known = 0;
	WIDE_LOOP
	for (int i = 0; i < r->count; i++)
		known |= 1 << r->transforms[i].kind;
	const int indexed = known >> COLOR_TABLE & 1;
	*opaque = (OpaqueLiterals) { .code = indexed ? GREEN : ALPHA };
	if (!indexed)
		opaque->there[known >> PREDICTOR & 1 ? 0 : 255] = 1;
	if (!indexed || r->count > 1)
		return;
	const Transform *const t = &r->transforms[0];
	const uint32_t *const colors = t->data, halves = t->shift ? opaque_halves(t) : 0;
	for (int i = 0; i < LITERALS; i++)
	LOOP(
		writes(i, bytes(opaque->there, LITERALS))
		keeps(i >= 0 && i <= LITERALS)
		keeps(!IS_LITERAL || ANY_LITERAL >= i || !opaque->there[ANY_LITERAL] || ALWAYS_OPAQUE(r))
		lessens(LITERALS - i)
	)
		opaque->there[i] = t->shift ? halves >> (i & 15) & halves >> (i >> 4) & 1 : colors[i] >> 24 == 255;
}

/* ---- The whole ---- */

/* In promises: what each of up to four transforms says about the tiles, and whether it is a prediction */
#define TILES_NOTED(r, i) ((i) >= (r)->count || (r)->transforms[i].kind != CROSS_COLOR || ((r)->transforms[i].shift >= 2 && (r)->transforms[i].shift <= 9))
#define NOT_PREDICTED(r, i) ((i) >= (r)->count || (r)->transforms[i].kind != PREDICTOR)
/* Find out which rows can repeat the one before without a look at their colors. A prediction adds something else to the same
 * raw pixels, and the other transforms are the same for all rows of a tile. */
/* Proof: unwind note_tiles.0:5 */
static void
note_tiles(Vp8lReader *r)
PROMISE(
	needs(object(r, sizeof(Vp8lReader)) && r->count >= 0 && r->count <= TRANSFORMS && TILES_NOTED(r, 0) && TILES_NOTED(r, 1) && TILES_NOTED(r, 2) && TILES_NOTED(r, 3))
	writes(r->alone, r->tile_rows)
	gives((r->alone == 0 || (r->alone == 1 && r->kind == VP8L_BGRA)) && r->tile_rows >= 4 && r->tile_rows <= VP8L_MOST_SIDE)
	gives(!r->alone || (NOT_PREDICTED(r, 0) && NOT_PREDICTED(r, 1) && NOT_PREDICTED(r, 2) && NOT_PREDICTED(r, 3)))
)
{
	r->alone = r->kind == VP8L_BGRA;
	r->tile_rows = VP8L_MOST_SIDE;       /* Only the first row of the picture has none before it. */
	for (int i = 0; i < r->count; i++) {
		if (r->transforms[i].kind == PREDICTOR)
			r->alone = 0;
		else if (r->transforms[i].kind == CROSS_COLOR)
			r->tile_rows = 1 << r->transforms[i].shift;
	}
}

/* Proof: unwind vp8l_open.0:6 */
Vp8lReader *
vp8l_open(const uint8_t *data, size_t size, int w, int h, Vp8lKind kind, uint32_t *again, int *status)
{
	Vp8lReader *const r = calloc(1, planned_constant(sizeof(*r), PLAN_VP8L_READER));
	Vp8lPicture *const main = calloc(1, planned_constant(sizeof(*main), PLAN_VP8L_READER));
	*status = 413;
	if (!r || !main) {
		free(r);
		free(main);
		return NULL;
	}
	r->main = main;
	start_bits(&r->bits, data, size);
	r->kind = kind;
	r->w = w;
	r->h = h;
	r->stride = 4 * ((size_t) (w + ROW_SLACK / 4 + 3) & ~(size_t) 3);
	int narrow = w, known = 0;
	/* The size and a hint about transparency are 37 bits. A version of 0 follows. */
	if (kind == VP8L_BGRA)
		r->bits.at = 37;
	*status = kind == VP8L_BGRA && take_bits(&r->bits, 3) ? 422 : 0;
	while (!*status && take_bits(&r->bits, 1)) {
		Transform t = { .kind = take_bits(&r->bits, 2) };
		/* Each one can only be there once. */
		*status = too_far(&r->bits) || known >> t.kind & 1 ? 422 : open_transform(&r->bits, &t, &narrow, h);
		known |= 1 << t.kind;
		if (!*status)
			r->transforms[r->count++] = t;
	}
	const int table = known == 1 << COLOR_TABLE;
	/* If there is nothing but a table, and only green matters, the codes can have the
	 * colors instead of their numbers. */
	uint32_t *const colors = kind == VP8L_GREEN && table && !*status && !r->transforms[0].shift ? r->transforms[0].data : NULL;
	OpaqueLiterals opaque;
	if (!*status && kind == VP8L_BGRA)
		find_opaque(r, &opaque);
	if (!*status)
		*status = open_main_picture(&r->bits, main, narrow, h, colors, kind == VP8L_BGRA ? &opaque : NULL, again);
	if (!*status && main->colors) {
		r->transforms[0].data = NULL;
		r->count = 0;
	}
	if (!*status && !(r->rows = malloc((1 + VP8L_MOST_ROWS) * r->stride)))
		*status = 413;
	/* libwebp has another loop for this case, which doesn't notice when only the
	 * last symbol ends behind the data. */
	r->lenient = main->plain && kind == VP8L_GREEN && table && !main->cache_bits;
	if (*status) {
		vp8l_close(r);
		return NULL;
	}
	note_tiles(r);
	adds_up(0, 0, 0, main->w);       /* 0 rows have 0 pixels. */
	return r;
}

/* Proof: unwind find_repeats.0:5 */
/* Which of these rows of the large picture repeat the one before them? There is a bit for each four. If the raw pixels
 * are the same, those of the result are, too, because each only depends on its own and on its tile. */
static uint32_t
find_repeats(const Vp8lReader *r, int count)
PROMISE(
	needs(object(r, sizeof(Vp8lReader)) && object(r->main, sizeof(Vp8lPicture)) && count >= 1 && count <= VP8L_MOST_ROWS)
	needs(r->y >= 0 && r->y <= VP8L_MOST_SIDE && r->tile_rows >= 4)
	writes()
	gives(returned < 1 << VP8L_MOST_ROWS / 4 && (r->y > 0 || returned % 2 == 0))
)
{
	const uint32_t rows = r->main->repeats.rows | ~0u << count;
	uint32_t repeats = 0;
	for (int i = 0; i < count; i += 4)
		if ((r->y + i) % r->tile_rows && (rows >> i & 15) == 15)
			repeats |= 1u << i / 4;
	return repeats;
}

/* Read the next rows of the large picture. Returns 0 if the data is damaged. */
static int
more_rows(Vp8lReader *r)
{
	const int n = r->h - r->y < VP8L_MOST_ROWS ? r->h - r->y : VP8L_MOST_ROWS;
	r->place = read_picture_rows(&r->bits, r->main, r->y, n);
	if (r->place < 0 || (r->y + n == r->h && too_far(&r->bits) && !r->lenient))
		return 0;
	r->ready = n;
	r->repeats = r->alone ? find_repeats(r, n) : 0;
	return 1;
}

const uint8_t *
vp8l_rows(Vp8lReader *r, int *count, size_t *stride)
{
	Vp8lPicture *const p = r->main;
	*count = 1;
	*stride = r->stride;
	if (!r->ready && !more_rows(r))
		return NULL;
	const int repeated = r->repeats & 1, fours = __builtin_ctz(repeated ? ~r->repeats : r->repeats | 1 << VP8L_MOST_ROWS / 4);
	const int n = 4 * fours < r->ready ? 4 * fours : r->ready, place = r->place;
	*count = n;
	adds_up(n, r->ready - n, r->ready, p->w);
	inside(0, n, r->ready, p->w);
	r->repeats >>= fours;
	r->ready -= n;
	r->place += (has_green(p) ? 1 : 4) * product(n, p->w);
	if (repeated) {
		*stride = 0;
		r->y += n;
		return r->newest;
	}
	const uint8_t *const pixels = p->pixels + place;
	const uint8_t *rows = r->rows;
	/* The large picture can have the levels already, or the numbers of them. */
	const int few = r->kind == VP8L_GREEN && has_green(p) ? r->count : TRANSFORMS;
	if (few == 0) {
		*stride = p->w;
		rows = pixels;
	}
	else if (few == 1 && r->transforms[0].kind == COLOR_TABLE) {
		row_facts(n, p->w);
		look_up_levels(r->rows, r->stride, pixels, p->w, r->w, n, r->transforms[0].data, r->transforms[0].shift);
	}
	else {
		undo_transforms(r, place, n);
		rows += r->stride;
	}
	r->y += n;
	row_facts(n, p->w);
	r->newest = rows + start_of_row(n - 1, *stride);
	return rows;
}

/* Proof: unwind vp8l_close.0:5 */
void
vp8l_close(Vp8lReader *r)
{
	if (!r)
		return;
	for (int i = 0; i < TRANSFORMS; i++)
		free(r->transforms[i].data);
	free_picture(r->main);
	free(r->main);
	free(r->rows);
	free(r);
}
