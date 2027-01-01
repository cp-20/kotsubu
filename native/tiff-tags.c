/* The directory of a TIFF file. Where files break the rules in ways that other
 * programs accept, this does the same as libtiff. */
#include "tiff-tags.h"
#include <string.h>
#include "geometry.h"

/* In a classic TIFF directory the count has two bytes (section 2). Only known tags take space here. */
enum { MOST_TAGS = UINT16_MAX };

enum { BYTE = 1, ASCII, SHORT, LONG, RATIONAL, SBYTE, UNDEFINED, SSHORT, SLONG, SRATIONAL, FLOAT, DOUBLE, IFD, LONG8 = 16, SLONG8, IFD8 };

/* The tags that matter */
#define TAGS(X) \
	X(WIDTH, 256) X(HEIGHT, 257) X(BITS, 258) X(COMPRESSION, 259) X(COLORS, 262) X(FILL_ORDER, 266) \
	X(STRIP_PLACES, 273) X(ORIENTATION, 274) X(SAMPLES, 277) X(STRIP_ROWS, 278) X(STRIP_SIZES, 279) X(PLANAR, 284) \
	X(FAX3, 292) X(PREDICTOR, 317) X(WHITE, 318) X(PALETTE, 320) \
	X(TILE_W, 322) X(TILE_H, 323) X(TILE_PLACES, 324) X(TILE_SIZES, 325) X(INKS, 332) X(DOT_RANGE, 336) X(EXTRA, 338) X(FORMAT, 339) \
	X(JPEG_TABLES, 347) X(JPEG_PROC, 512) X(STREAM, 513) X(STREAM_SIZE, 514) X(RESTART, 515) \
	X(OLD_PREDICTORS, 517) X(OLD_SHIFTS, 518) X(OLD_Q, 519) X(OLD_DC, 520) X(OLD_AC, 521) \
	X(LUMA, 529) X(SHARING, 530) X(BLACK_WHITE, 532) X(MATTE, 32995) X(DATA_TYPE, 32996) X(PROFILE, 34675)

enum {
#define NAME(name, tag) TAG_##name,
	TAGS(NAME)
#undef NAME
	TAG_COUNT
};
/* What the file has for each of them */
typedef struct {
	TiffValues of[TAG_COUNT];
} Tags;

/* In promises: all of these values are inside of the file. */
anything(any_tag);
#define TAGS_INSIDE(t, tags) (object(tags, sizeof(Tags)) && ALL_INSIDE(t, tags))
#define ALL_INSIDE(t, tags) whichever(any_tag, TAG_COUNT, TIFF_VALUES(t, (tags)->of[any_tag]))

/* ---- Numbers ---- */

/* A number of 1, 2, 4 or 8 bytes */
static uint64_t
number_in_file(const uint8_t *p, int size, int big)
PROMISE(
	needs(size >= 1 && size <= 8 && object(p, size))
	writes()
	gives(size > 4 || returned <= UINT32_MAX)
	gives(size > 2 || returned <= 65535)
)
{
	uint64_t v = 0;
	for (int i = 0; i < size; i++)
	LOOP(
		writes(i, v)
		keeps(i >= 0 && i <= size && (i > 4 || v >> 8 * i == 0))
		lessens(size - i)
	)
		v = v << 8 | p[big ? i : size - 1 - i];
	return v;
}

/* The binary logarithm of the size of a value, or -1 */
static int
type_shift(int type)
{
	static const int8_t shifts[19] = { -1, 0, 0, 1, 2, 3, 0, 0, 1, 2, 3, 2, 3, 2, -1, -1, 3, 3, 3 };
	return type >= 0 && type < 19 ? shifts[type] : -1;
}

uint32_t
tiff_integer(const Tiff *t, TiffValues v, uint32_t i)
{
	const int size = 1 << v.shift;
	const uint64_t n = number_in_file(t->file + v.at + (i << v.shift), size, t->big);
	switch (v.type) {
	case SBYTE:
	case SSHORT:
	case SLONG:
	case SLONG8:
		if (n >> (8 * size - 1))
			return UINT32_MAX;
		break;
	case BYTE:
	case SHORT:
	case LONG:
	case IFD:
	case LONG8:
	case IFD8:
		break;
	default:
		return UINT32_MAX;
	}
	return n < UINT32_MAX ? n : UINT32_MAX;
}

double
tiff_real(const Tiff *t, TiffValues v, uint32_t i)
{
	const uint8_t *const p = t->file + v.at + (i << v.shift);
	const uint64_t n = number_in_file(p, 1 << v.shift, t->big);
	if (v.type == FLOAT) {
		const uint32_t bits = n;
		float f;
		memcpy(&f, &bits, 4);
		return f;
	}
	if (v.type == DOUBLE) {
		double d;
		memcpy(&d, &n, 8);
		return d;
	}
	if ((v.type == RATIONAL || v.type == SRATIONAL) && v.shift == 3) {
		const uint32_t over = number_in_file(p, 4, t->big), under = number_in_file(p + 4, 4, t->big);
		if (!under)
			return 0;
		return v.type == RATIONAL ? (double) over / under : (double) (int32_t) over / (int32_t) under;
	}
	return tiff_integer(t, v, i);
}

/* The first number of a tag, or the usual one if the file doesn't have it */
static uint32_t
one(const Tiff *t, TiffValues v, uint32_t usual)
PROMISE(needs(TIFF_FILE(t) && TIFF_VALUES(t, v)) writes() gives(v.count || returned == usual))
{
	return v.count ? tiff_integer(t, v, 0) : usual;
}

/* The same if there is one for each sample. They have to be equal. */
static uint32_t
same(const Tiff *t, TiffValues v, uint32_t usual)
PROMISE(needs(TIFF_FILE(t) && t->samples >= 1 && TIFF_VALUES(t, v)) writes())
{
	const uint32_t first = one(t, v, usual);
	for (uint32_t i = 1; i < v.count && i < (uint32_t) t->samples; i++)
	LOOP(writes(i) keeps(i >= 1 && i <= (uint32_t) t->samples) lessens((uint32_t) t->samples - i))
		if (tiff_integer(t, v, i) != first)
			return UINT32_MAX;
	return first;
}

/* ---- The directory ---- */

/* Which of them this is, or TAG_COUNT for another one */
static unsigned
find_tag(unsigned tag)
PROMISE(needs(1) writes() gives(returned <= TAG_COUNT))
{
	switch (tag) {
#define CASE(name, tag) case tag: return TAG_##name;
	TAGS(CASE)
#undef CASE
	}
	return TAG_COUNT;
}

/* Proof: choose */
static TiffValues
tag_values(const Tiff *t, const Tags *tags, unsigned i)
PROMISE(
	needs(object(t, sizeof(Tiff)) && TAGS_INSIDE(t, tags))
	needs(i < TAG_COUNT && choose(any_tag, i))
	writes()
	gives(TIFF_VALUES(t, returned))
)
{
	(void) t;
	return tags->of[i];
}

/* The values of the tag at a place in the file. Those which aren't in the file don't count. */
static TiffValues
values_in_file(const Tiff *t, size_t at)
PROMISE(
	needs(TIFF_FILE(t) && t->size >= 20 && at <= t->size - (t->large ? 20 : 12))
	writes()
	gives(TIFF_VALUES(t, returned))
)
{
	const uint8_t *const p = t->file + at;
	const int offset = t->large ? 8 : 4, type = number_in_file(p + 2, 2, t->big), shift = type_shift(type);
	const TiffValues none = { .type = type };
	const uint64_t values = number_in_file(p + 4, offset, t->big);
	if (shift < 0 || !values || values > t->size >> shift)
		return none;
	const size_t bytes = (size_t) values << shift;
	const uint64_t place = bytes <= (unsigned) offset ? at + 4 + offset : number_in_file(p + 4 + offset, offset, t->big);
	return place <= t->size - bytes ? (TiffValues) { place, values, type, shift } : none;
}

/* Collect the tags. If there are several of a kind, the first one counts. */
static int
read_directory(Tiff *t, Tags *tags)
PROMISE(
	needs(TIFF_FILE(t) && TAGS_INSIDE(t, tags))
	writes(t->big, t->large, *tags)
	gives(ALL_INSIDE(t, tags))
)
{
	if (t->size < 16)
		return 422;
	t->big = t->file[0] == 'M';
	const uint64_t version = number_in_file(t->file + 2, 2, t->big);
	if (version != 42 && version != 43)
		return 422;
	t->large = version == 43;
	/* The bytes of an offset, of the number of tags, and of a tag: what it is, the type and
	 * the number of its values, and the values or their offset */
	const int offset = t->large ? 8 : 4, head = t->large ? 8 : 2, entry = 4 + 2 * offset;
	const uint64_t start = number_in_file(t->file + (t->large ? 8 : 4), offset, t->big);
	if (start < 8 || start > t->size - head)
		return 422;
	const uint64_t count = number_in_file(t->file + start, head, t->big);
	size_t at = start + head;
	if (!count || count > MOST_TAGS)
		return 422;
	for (int left = count; left > 0; left--, at += entry)
	LOOP(
		writes(left, at, *tags)
		keeps(left >= 0 && left <= MOST_TAGS && at <= t->size && ALL_INSIDE(t, tags))
		lessens(left)
	)
	{
		if (t->size - at < (unsigned) entry)
			return 422;
		const unsigned tag = find_tag(number_in_file(t->file + at, 2, t->big));
		if (tag < TAG_COUNT && !tags->of[tag].type)
			tags->of[tag] = values_in_file(t, at);
	}
	return 0;
}

/* ---- What it means ---- */

static int
known_compression(uint32_t c)
{
	switch (c) {
	case TIFF_PLAIN: case TIFF_FAX_ROWS: case TIFF_FAX3: case TIFF_FAX4: case TIFF_LZW: case TIFF_OLD_JPEG:
	case TIFF_JPEG: case TIFF_DEFLATE: case TIFF_NEXT: case TIFF_FAX_WORDS: case TIFF_PACKBITS: case TIFF_THUNDER:
	case TIFF_PIXAR: case TIFF_OLD_DEFLATE: case TIFF_LOG: case TIFF_LOG24: case TIFF_WEBP:
		return 1;
	}
	return 0;
}

static int
is_fax(const Tiff *t)
{
	return t->compression == TIFF_FAX_ROWS || t->compression == TIFF_FAX3 || t->compression == TIFF_FAX4 || t->compression == TIFF_FAX_WORDS;
}

/* PhotometricInterpretation */
static int
read_colors(Tiff *t, const Tags *tags)
{
	enum { WHITE_IS_0, BLACK_IS_0, RGB, PALETTE, SEPARATED = 5, YCC, LAB = 8, LOG_L = 32844, LOG_LUV };
	/* Without the tag, the number of samples tells what they are. */
	const uint32_t extra = tag_values(t, tags, TAG_EXTRA).count;
	const int first = t->samples - (extra < (uint32_t) t->samples ? (int) extra : 0);
	const uint32_t usual = t->compression == TIFF_OLD_JPEG && t->samples == 3 ? YCC : first >= 3 ? RGB :
		is_fax(t) ? WHITE_IS_0 : BLACK_IS_0;
	uint32_t colors = one(t, tag_values(t, tags, TAG_COLORS), usual);
	/* Old lossy JPEG files say RGB for YCbCr. */
	if (t->compression == TIFF_OLD_JPEG && !t->old_predictor && colors == RGB)
		colors = YCC;
	if (colors == PALETTE && !tag_values(t, tags, TAG_PALETTE).count) {
		if (t->bits < 8)
			return 422;
		colors = t->samples == 3 ? RGB : BLACK_IS_0;
	}
	const int log = t->compression == TIFF_LOG || t->compression == TIFF_LOG24;
	if (log != (colors == LOG_L || colors == LOG_LUV))
		return 415;
	t->channels = 3;
	switch (colors) {
	case LOG_L:
		if (t->compression == TIFF_LOG24)
			return 415;
		/* fall through */
	case WHITE_IS_0:
	case BLACK_IS_0:
		t->colors = TIFF_GRAY;
		t->inverted = colors == WHITE_IS_0;
		t->channels = 1;
		break;
	case RGB:
	case LOG_LUV:
		t->colors = TIFF_RGB;
		break;
	case PALETTE:
		t->colors = TIFF_PALETTE;
		t->channels = 1;
		break;
	case SEPARATED:
		/* Other inks than cyan, magenta, yellow and black have no known color. */
		if (one(t, tag_values(t, tags, TAG_INKS), 1) != 1)
			return 415;
		t->colors = TIFF_CMYK;
		t->channels = 4;
		break;
	case YCC:
		t->colors = TIFF_YCC;
		break;
	case LAB:
		/* Section 23: one color component means L* alone. */
		t->colors = first == 1 ? TIFF_LIGHTNESS : TIFF_LAB;
		t->channels = first == 1 ? 1 : 3;
		break;
	default:
		return 415;
	}
	/* A pixel of LogLuv data has a single number for all of its colors. */
	if (colors == LOG_LUV && t->samples == 1)
		t->samples = 3;
	return t->samples < t->channels ? 415 : 0;
}

/* Does a sample behind the colors give their opacity? Files have to say that. If they don't,
 * this depends on the kind of picture, as it always did with libtiff. */
static enum TiffAlpha
unknown_alpha(const Tiff *t, int tiled)
{
	const int whole = !tiled && !t->planar;
	if (t->colors == TIFF_RGB && t->samples == 4)
		return whole ? TIFF_STRAIGHT : TIFF_ASSOCIATED;
	return t->colors == TIFF_GRAY && t->samples == 2 && whole ? TIFF_STRAIGHT : TIFF_OPAQUE;
}

static int
read_alpha(Tiff *t, const Tags *tags)
{
	const int more = t->samples - t->channels;
	const TiffValues extra = tag_values(t, tags, TAG_EXTRA), matte = tag_values(t, tags, TAG_MATTE);
	uint32_t kind = unknown_alpha(t, tag_values(t, tags, TAG_TILE_W).count || tag_values(t, tags, TAG_TILE_H).count);
	if (extra.count) {
		if (extra.count > (uint32_t) t->samples)
			return 422;
		/* Section 8: the tag describes each extra sample, in order. */
		kind = TIFF_OPAQUE;
		for (uint32_t i = 0; i < extra.count && i < (uint32_t) more; i++)
		LOOP(writes(i, kind, t->skip) keeps(i <= extra.count && kind == TIFF_OPAQUE) lessens(extra.count - i))
			if ((kind = tiff_integer(t, extra, i))) {
				t->skip = i;
				break;
			}
		/* Corel Draw writes this. */
		if (kind == 999)
			kind = TIFF_STRAIGHT;
		if (kind > TIFF_STRAIGHT)
			return 422;
	}
	else if (matte.count)
		kind = one(t, matte, 0) ? TIFF_ASSOCIATED : TIFF_OPAQUE;
	t->alpha = more ? kind : TIFF_OPAQUE;
	return 0;
}

/* BitsPerSample and SampleFormat */
static int
read_depth(Tiff *t, const Tags *tags)
{
	enum { UNSIGNED = 1, SIGNED, REAL, UNKNOWN };
	const uint32_t bits = same(t, tag_values(t, tags, TAG_BITS), t->compression == TIFF_OLD_JPEG ? 8 : 1);
	uint32_t format = same(t, tag_values(t, tags, TAG_FORMAT), UNSIGNED);
	if (!tag_values(t, tags, TAG_FORMAT).count && tag_values(t, tags, TAG_DATA_TYPE).count) {
		/* An old tag with other numbers */
		const uint32_t old = same(t, tag_values(t, tags, TAG_DATA_TYPE), 0);
		format = old == 0 ? UNKNOWN : old == 1 ? SIGNED : old == 2 ? UNSIGNED : old == 3 ? REAL : UINT32_MAX;
	}
	if (!bits || bits == UINT32_MAX || !format || format == UINT32_MAX)
		return 422;
	/* These say how to store the decoded numbers, and don't change the colors. */
	if (t->compression == TIFF_LOG || t->compression == TIFF_LOG24) {
		t->bits = 8;
		return bits == 8 || bits == 16 || bits == 32 ? 0 : 415;
	}
	/* Signed numbers would need a range, and complex ones have no color. */
	if (format == SIGNED || format > UNKNOWN)
		return 415;
	t->bits = bits < 64 ? bits : 64;
	t->real = format == REAL;
	return t->real ? t->bits == 16 || t->bits == 32 ? 0 : 415 : t->bits == 1 || t->bits == 2 || t->bits == 4 || t->bits == 8 || t->bits == 16 ? 0 : 415;
}

/* Which samples each kind of colors can have */
static int
check_depth(const Tiff *t)
{
	switch (t->colors) {
	case TIFF_GRAY:
	case TIFF_RGB:
		return 0;
	case TIFF_LAB:
		return !t->real && t->bits >= 8 ? 0 : 415;
	case TIFF_CMYK:
		return t->bits <= 16 && !t->real ? 0 : 415;
	case TIFF_LIGHTNESS:
	case TIFF_YCC:
		return t->bits == 8 && !t->real ? 0 : 415;
	default:
		return t->bits <= 8 ? 0 : 415;
	}
}

/* What the compressions can have */
static int
check_compression(const Tiff *t)
{
	switch (t->compression) {
	case TIFF_FAX_ROWS:
	case TIFF_FAX3:
	case TIFF_FAX4:
	case TIFF_FAX_WORDS:
		return t->bits == 1 && tiff_step(t) == 1 ? 0 : 422;
	case TIFF_THUNDER:
		return t->bits == 4 && tiff_step(t) == 1 ? 0 : 422;
	case TIFF_NEXT:
		return t->bits == 2 ? 0 : 422;
	case TIFF_OLD_JPEG:
		return t->bits == 8 && !t->real && t->samples == t->channels && t->samples <= 3 ? 0 : 415;
	case TIFF_JPEG:
		return t->bits == 8 && !t->real ? 0 : 415;
	case TIFF_WEBP:
		return t->bits == 8 && !t->real && !t->planar && (t->samples == 3 || t->samples == 4) ? 0 : 422;
	case TIFF_PIXAR:
		return t->bits >= 8 ? 0 : 422;
	case TIFF_LOG:
	case TIFF_LOG24:
		return t->samples == t->channels && (!t->planar || t->samples == 1) ? 0 : 415;
	case TIFF_LZW:
	case TIFF_DEFLATE:
	case TIFF_OLD_DEFLATE:
		return t->predictor == 1 || t->predictor == 2 || (t->predictor == 3 && t->real) ? 0 : 422;
	default:
		return 0;
	}
}

/* YCbCrSubSampling */
static int
read_sharing(Tiff *t, const Tags *tags)
{
	t->across_y = t->down_y = t->old_across = t->old_down = 1;
	if (t->colors != TIFF_YCC)
		return 0;
	if (t->compression == TIFF_JPEG && !t->planar) {
		/* JPEG data says how it shares its colors. Only the usual matrix and range
		 * can be left to the JPEG reader (TIFF Technical Note 2). */
		if (tiff_usual_ycc(t)) {
			t->colors = TIFF_RGB;
			t->jpeg_ycc = 1;
		}
		return t->samples == 3 ? 0 : 415;
	}
	const TiffValues sharing = tag_values(t, tags, TAG_SHARING);
	const uint32_t x = one(t, sharing, 2), y = sharing.count > 1 ? tiff_integer(t, sharing, 1) : sharing.count ? x : 2;
	if ((x != 1 && x != 2 && x != 4) || (y != 1 && y != 2 && y != 4))
		return 422;
	if (t->compression == TIFF_OLD_JPEG) {
		t->old_across = x;
		t->old_down = y;
		return 0;
	}
	if (x == 1 && y == 1)
		return 0;
	/* Only two rows may share their colors if they are shared less across, which TIFF 6.0 doesn't
	 * allow. But ffmpeg writes such files. */
	if (t->samples != 3 || t->compression == TIFF_WEBP || t->compression == TIFF_PIXAR || (x < y && y > 2) || (int) x > t->w || (int) y > t->h)
		return 415;
	if (t->planar) {
		t->sub_x = x;
		t->sub_y = y;
	} else {
		t->across_y = x;
		t->down_y = y;
	}
	return 0;
}

int
tiff_usual_ycc(const Tiff *t)
{
	static const float luma[3] = { 0.299f, 0.587f, 0.114f }, limits[6] = { 0, 255, 128, 255, 128, 255 };
	int same = 1;
	for (int i = 0; i < 3 && t->luma.count >= 3; i++)
		same &= (float) tiff_real(t, t->luma, i) == luma[i];
	for (int i = 0; i < 6 && t->black_white.count >= 6; i++)
		same &= (float) tiff_real(t, t->black_white, i) == limits[i];
	return same;
}

static int
is_predicted(const Tiff *t)
{
	return t->predictor > 1 && (t->compression == TIFF_LZW || t->compression == TIFF_DEFLATE || t->compression == TIFF_OLD_DEFLATE);
}

/* There is no rule for the prediction of units with shared colors. Only libtiff has one, if the
 * bytes of a strip or tile are as many as for complete rows of pixels with three samples. */
static int
has_shared_prediction(const Tiff *t)
{
	const uint64_t row = t->row_bytes;
	return t->tiled ? row * (t->part_h / t->down_y) % (3 * (uint64_t) t->part_w) == 0 : row % (3 * t->down_y) == 0;
}

/* How many samples the rows of a strip or tile have, or 0 for too many. It is at least as wide
 * as the pixels which count. */
static int
line_samples(uint32_t part_w, uint32_t w, uint32_t step)
PROMISE(
	needs(w >= 1 && w <= part_w && w <= MOST_SOURCE && part_w <= 1 << 20 && step >= 1 && step <= 65535)
	writes()
	gives(returned >= 0 && returned <= TIFF_MOST_LINE)
	gives(returned == 0 || TIFF_LINE(returned, (int) part_w, w, step))
)
{
	few_samples(w, step);
	const uint64_t all = product(w, step) + (uint64_t) (part_w - w) * step;
	return all <= TIFF_MOST_LINE ? all : 0;
}

int
tiff_measure(Tiff *t)
{
	t->line = line_samples(t->part_w, TIFF_WIDTH(t), tiff_step(t));
	if (!t->line || TIFF_SAMPLE_BYTES(t->bits, (size_t) t->line) > TIFF_MOST_ROW)
		return 413;
	t->row_bytes = TIFF_ROW_BYTES(t);
	return 0;
}

/* The strips or tiles */
static int
read_grid(Tiff *t, const Tags *tags)
{
	const int tiled = tag_values(t, tags, TAG_TILE_W).count || tag_values(t, tags, TAG_TILE_H).count;
	uint32_t w = t->w, h = t->h;
	if (tiled) {
		w = one(t, tag_values(t, tags, TAG_TILE_W), 0);
		h = one(t, tag_values(t, tags, TAG_TILE_H), 0);
		if (t->compression == TIFF_THUNDER)
			return 422;
	}
	else {
		/* A strip isn't higher than the picture. */
		const uint32_t rows = one(t, tag_values(t, tags, TAG_STRIP_ROWS), h);
		if (!rows)
			return 422;
		h = rows < h ? rows : h;
	}
	if (!w || !h || w == UINT32_MAX || h == UINT32_MAX)
		return 422;
	if (w > 1 << 20 || h > 1 << 20)
		return 413;
	t->tiled = tiled;
	t->part_w = w;
	t->part_h = h;
	if (tiff_measure(t))
		return 413;
	if (is_predicted(t) && TIFF_SHARED(t) && !has_shared_prediction(t))
		return 422;
	t->columns = (t->w + t->part_w - 1) / t->part_w;
	t->rows = (t->h + t->part_h - 1) / t->part_h;
	/* Some files use the tags for strips although they have tiles. */
	const TiffValues places = tag_values(t, tags, TAG_TILE_PLACES), sizes = tag_values(t, tags, TAG_TILE_SIZES);
	t->places = tag_values(t, tags, TAG_STRIP_PLACES);
	t->sizes = tag_values(t, tags, TAG_STRIP_SIZES);
	if (places.count && (tiled || !t->places.count))
		t->places = places;
	if (sizes.count && (tiled || !t->sizes.count))
		t->sizes = sizes;
	return t->places.count || t->compression == TIFF_OLD_JPEG ? 0 : 422;
}

int
tiff_tags(Tiff *t, const uint8_t *file, size_t size)
{
	*t = (Tiff) { .file = file, .size = size };
	Tags tags = { 0 };
	int status = read_directory(t, &tags);
	if (status)
		return status;
	const uint32_t w = one(t, tag_values(t, &tags, TAG_WIDTH), 0), h = one(t, tag_values(t, &tags, TAG_HEIGHT), 0);
	if (!w || !h || w == UINT32_MAX || h == UINT32_MAX)
		return 422;
	/* An unsupported kind counts before a large size. */
	t->w = w < 65536 ? w : 65536;
	t->h = h < 65536 ? h : 65536;
	const uint32_t compression = one(t, tag_values(t, &tags, TAG_COMPRESSION), TIFF_PLAIN);
	if (compression == UINT32_MAX)
		return 422;
	if (!known_compression(compression))
		return 415;
	t->compression = compression;
	const int colored = compression == TIFF_OLD_JPEG && one(t, tag_values(t, &tags, TAG_COLORS), 6) >= 2;
	const uint32_t samples = one(t, tag_values(t, &tags, TAG_SAMPLES), colored ? 3 : 1);
	const uint32_t planar = one(t, tag_values(t, &tags, TAG_PLANAR), 1), orientation = one(t, tag_values(t, &tags, TAG_ORIENTATION), 1);
	if (!samples || samples > 65535 || planar < 1 || planar > 2)
		return 422;
	t->samples = samples;
	t->planar = planar == 2 && samples > 1;
	t->orientation = orientation >= 1 && orientation <= 8 ? orientation : 1;
	t->reversed = one(t, tag_values(t, &tags, TAG_FILL_ORDER), 1) == 2;
	t->predictor = one(t, tag_values(t, &tags, TAG_PREDICTOR), 1);
	t->fax_options = one(t, tag_values(t, &tags, TAG_FAX3), 0);
	/* TIFF 6.0 section 22. In an interleaved scan the components have the same
	 * predictor and point transform. Only the latter has a default. */
	if (compression == TIFF_OLD_JPEG && one(t, tag_values(t, &tags, TAG_JPEG_PROC), 1) == 14) {
		const uint32_t predictor = same(t, tag_values(t, &tags, TAG_OLD_PREDICTORS), 0);
		const uint32_t shift = same(t, tag_values(t, &tags, TAG_OLD_SHIFTS), 0);
		if (!predictor || predictor > 7 || shift >= 8)
			return 415;
		t->old_predictor = predictor;
		t->old_shift = shift;
	}
	if ((status = read_depth(t, &tags)) || (status = read_colors(t, &tags)) || (status = read_alpha(t, &tags)))
		return status;
	t->luma = tag_values(t, &tags, TAG_LUMA);
	t->black_white = tag_values(t, &tags, t->colors == TIFF_CMYK ? TAG_DOT_RANGE : TAG_BLACK_WHITE);
	if ((status = check_depth(t)) || (status = check_compression(t)) || (status = read_sharing(t, &tags)))
		return status;
	if (w > MOST_SOURCE || h > MOST_SOURCE || product(h, w) > MOST_STILL_PIXELS)
		return 413;
	if ((status = read_grid(t, &tags)))
		return status;
	t->palette = tag_values(t, &tags, TAG_PALETTE);
	t->white = tag_values(t, &tags, TAG_WHITE);
	const TiffValues profile = tag_values(t, &tags, TAG_PROFILE);
	if (profile.shift == 0)
		t->profile = profile;
	t->tables = tag_values(t, &tags, TAG_JPEG_TABLES);
	t->stream = tag_values(t, &tags, TAG_STREAM);
	t->stream_size = tag_values(t, &tags, TAG_STREAM_SIZE);
	t->restart = tag_values(t, &tags, TAG_RESTART);
	t->old_tables[0] = tag_values(t, &tags, TAG_OLD_Q);
	t->old_tables[1] = tag_values(t, &tags, TAG_OLD_DC);
	t->old_tables[2] = tag_values(t, &tags, TAG_OLD_AC);
	return 0;
}
