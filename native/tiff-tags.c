/* The directory of a TIFF file. Where files break the rules in ways that other
 * programs accept, this does the same as libtiff. */
#include "tiff-tags.h"
#include <math.h>
#include <string.h>

enum { MOST_TAGS = 4096 };

enum { BYTE = 1, ASCII, SHORT, LONG, RATIONAL, SBYTE, UNDEFINED, SSHORT, SLONG, SRATIONAL, FLOAT, DOUBLE, IFD, LONG8 = 16, SLONG8, IFD8 };

/* The tags that matter, in the order of the structure below */
#define TAGS(X) \
	X(width, 256) X(height, 257) X(bits, 258) X(compression, 259) X(colors, 262) X(fill_order, 266) \
	X(strip_places, 273) X(orientation, 274) X(samples, 277) X(strip_rows, 278) X(strip_sizes, 279) X(planar, 284) \
	X(fax3, 292) X(predictor, 317) X(white, 318) X(palette, 320) \
	X(tile_w, 322) X(tile_h, 323) X(tile_places, 324) X(tile_sizes, 325) X(inks, 332) X(extra, 338) X(format, 339) \
	X(jpeg_tables, 347) X(stream, 513) X(stream_size, 514) X(restart, 515) X(old_q, 519) X(old_dc, 520) X(old_ac, 521) \
	X(luma, 529) X(sharing, 530) X(black_white, 532) X(matte, 32995) X(data_type, 32996) X(profile, 34675)

typedef struct {
#define FIELD(name, tag) TiffValues name;
	TAGS(FIELD)
#undef FIELD
} Tags;

/* ---- Numbers ---- */

/* A number of 2, 4 or 8 bytes */
static uint64_t
number(const uint8_t *p, int size, int big)
{
	uint64_t v = 0;
	for (int i = 0; i < size; i++)
		v = v << 8 | p[big ? i : size - 1 - i];
	return v;
}

static int
type_size(int type)
{
	static const uint8_t sizes[19] = { 0, 1, 1, 2, 4, 8, 1, 1, 2, 4, 8, 4, 8, 4, 0, 0, 8, 8, 8 };
	return type < 19 ? sizes[type] : 0;
}

uint32_t
tiff_integer(const Tiff *t, const TiffValues *v, uint32_t i)
{
	const int size = type_size(v->type);
	const uint64_t n = number(t->file + v->at + i * size, size, t->big);
	switch (v->type) {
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

float
tiff_real(const Tiff *t, const TiffValues *v, uint32_t i)
{
	const int size = type_size(v->type);
	const uint8_t *const p = t->file + v->at + i * size;
	const uint64_t n = number(p, size, t->big);
	if (v->type == FLOAT) {
		const uint32_t bits = n;
		float f;
		memcpy(&f, &bits, 4);
		return f;
	}
	if (v->type == DOUBLE) {
		double d;
		memcpy(&d, &n, 8);
		return d;
	}
	if (v->type == RATIONAL || v->type == SRATIONAL) {
		const uint32_t over = number(p, 4, t->big), under = number(p + 4, 4, t->big);
		if (!under)
			return 0;
		return v->type == RATIONAL ? (double) over / under : (double) (int32_t) over / (int32_t) under;
	}
	return tiff_integer(t, v, i);
}

/* The first number of a tag, or the usual one if the file doesn't have it */
static uint32_t
one(const Tiff *t, const TiffValues *v, uint32_t usual)
{
	return v->count ? tiff_integer(t, v, 0) : usual;
}

/* The same if there is one for each sample. They have to be equal. */
static uint32_t
same(const Tiff *t, const TiffValues *v, uint32_t usual)
{
	const uint32_t first = one(t, v, usual);
	for (uint32_t i = 1; i < v->count && i < (uint32_t) t->samples; i++)
		if (tiff_integer(t, v, i) != first)
			return UINT32_MAX;
	return first;
}

/* ---- The directory ---- */

/* Where the values of this tag belong */
static TiffValues *
place_for(Tags *tags, unsigned tag)
{
	switch (tag) {
#define CASE(name, tag) case tag: return &tags->name;
	TAGS(CASE)
#undef CASE
	}
	return NULL;
}

/* Collect the tags. If there are several of a kind, the first one counts. */
static int
read_directory(Tiff *t, Tags *tags)
{
	if (t->size < 16)
		return 422;
	t->big = t->file[0] == 'M';
	const uint64_t version = number(t->file + 2, 2, t->big);
	if (version != 42 && version != 43)
		return 422;
	t->large = version == 43;
	/* The bytes of an offset, of the number of tags, and of a tag: what it is, the type and
	 * the number of its values, and the values or their offset */
	const int offset = t->large ? 8 : 4, head = t->large ? 8 : 2, entry = 4 + 2 * offset;
	const uint64_t start = number(t->file + (t->large ? 8 : 4), offset, t->big);
	if (start < 8 || start > t->size - head)
		return 422;
	const uint64_t count = number(t->file + start, head, t->big);
	size_t at = start + head;
	if (!count || count > MOST_TAGS || count * entry > t->size - at)
		return 422;
	for (int i = 0; i < (int) count; i++, at += entry) {
		const uint8_t *const p = t->file + at;
		TiffValues *const v = place_for(tags, number(p, 2, t->big));
		if (!v || v->type)
			continue;
		v->type = number(p + 2, 2, t->big);
		const int size = type_size(v->type);
		const uint64_t values = number(p + 4, offset, t->big);
		if (!size || !values || values > t->size / size)
			continue;
		const uint64_t place = values * size <= (unsigned) offset ? at + 4 + offset : number(p + 4 + offset, offset, t->big);
		if (place > t->size - values * size)
			continue;
		v->at = place;
		v->count = values;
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
	const int first = tags->extra.count && (int) tags->extra.count < t->samples ? t->samples - (int) tags->extra.count : t->samples;
	const uint32_t usual = t->compression == TIFF_OLD_JPEG && t->samples == 3 ? YCC : first >= 3 ? RGB :
		is_fax(t) ? WHITE_IS_0 : BLACK_IS_0;
	uint32_t colors = one(t, &tags->colors, usual);
	/* Old JPEG files say RGB for YCbCr. */
	if (t->compression == TIFF_OLD_JPEG && colors == RGB)
		colors = YCC;
	if (colors == PALETTE && !tags->palette.count) {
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
		if (one(t, &tags->inks, 1) != 1)
			return 415;
		t->colors = TIFF_CMYK;
		t->channels = 4;
		break;
	case YCC:
		t->colors = TIFF_YCC;
		break;
	case LAB:
		t->colors = TIFF_LAB;
		break;
	default:
		return 415;
	}
	/* A pixel of LogLuv data has a single number for all of its colors. */
	if (colors == LOG_LUV && t->samples == 1)
		t->samples = 3;
	return t->samples < t->channels ? 415 : 0;
}

/* Is the first sample behind the colors their opacity? Files have to say that. If they don't,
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
	uint32_t kind = unknown_alpha(t, tags->tile_w.count || tags->tile_h.count);
	if (tags->extra.count) {
		if (tags->extra.count > (uint32_t) t->samples)
			return 422;
		kind = tiff_integer(t, &tags->extra, 0);
		/* Corel Draw writes this. */
		if (kind == 999)
			kind = TIFF_STRAIGHT;
		if (kind > TIFF_STRAIGHT)
			return 422;
	}
	else if (tags->matte.count)
		kind = one(t, &tags->matte, 0) ? TIFF_ASSOCIATED : TIFF_OPAQUE;
	t->alpha = more ? kind : TIFF_OPAQUE;
	return 0;
}

/* BitsPerSample and SampleFormat */
static int
read_depth(Tiff *t, const Tags *tags)
{
	enum { UNSIGNED = 1, SIGNED, REAL, UNKNOWN };
	const uint32_t bits = same(t, &tags->bits, t->compression == TIFF_OLD_JPEG ? 8 : 1);
	uint32_t format = same(t, &tags->format, UNSIGNED);
	if (!tags->format.count && tags->data_type.count) {
		/* An old tag with other numbers */
		const uint32_t old = same(t, &tags->data_type, 0);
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
	return t->real ? t->bits == 32 ? 0 : 415 : t->bits == 1 || t->bits == 2 || t->bits == 4 || t->bits == 8 || t->bits == 16 ? 0 : 415;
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
		return t->predictor == 1 || (t->predictor == 2 && t->bits >= 8) || (t->predictor == 3 && t->real) ? 0 : 422;
	default:
		return 0;
	}
}

/* YCbCrSubSampling */
static int
read_sharing(Tiff *t, const Tags *tags)
{
	t->across_y = t->down_y = 1;
	if (t->colors != TIFF_YCC)
		return 0;
	if (t->compression == TIFF_JPEG && !t->planar) {
		/* JPEG data says how it shares its colors. */
		t->colors = TIFF_RGB;
		t->jpeg_ycc = 1;
		return t->samples == 3 ? 0 : 415;
	}
	const uint32_t x = one(t, &tags->sharing, 2), y = tags->sharing.count > 1 ? tiff_integer(t, &tags->sharing, 1) : tags->sharing.count ? x : 2;
	if ((x != 1 && x != 2 && x != 4) || (y != 1 && y != 2 && y != 4))
		return 422;
	if (t->compression == TIFF_OLD_JPEG) {
		t->old_across = x;
		t->old_down = y;
		return 0;
	}
	t->across_y = x;
	t->down_y = y;
	if (x == 1 && y == 1)
		return 0;
	/* Several pixels share their colors, so these are in units of their own. */
	if (t->planar || t->samples != 3 || t->compression == TIFF_WEBP || t->compression == TIFF_PIXAR || x < y || (int) x > t->w || (int) y > t->h)
		return 415;
	return 0;
}

int
tiff_usual_ycc(const Tiff *t)
{
	static const float luma[3] = { 0.299f, 0.587f, 0.114f }, limits[6] = { 0, 255, 128, 255, 128, 255 };
	int same = 1;
	for (int i = 0; i < 3 && t->luma.count >= 3; i++)
		same &= fabsf(tiff_real(t, &t->luma, i) - luma[i]) < 1e-3f;
	for (int i = 0; i < 6 && t->black_white.count >= 6; i++)
		same &= tiff_real(t, &t->black_white, i) == limits[i];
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
	const uint64_t row = (uint64_t) ((t->part_w + t->across_y - 1) / t->across_y) * (t->across_y * t->down_y + 2);
	return t->tiled ? row * (t->part_h / t->down_y) % (3 * (uint64_t) t->part_w) == 0 : row % (3 * t->down_y) == 0;
}

/* The strips or tiles */
static int
read_parts(Tiff *t, const Tags *tags)
{
	const int tiled = tags->tile_w.count || tags->tile_h.count;
	uint32_t w = t->w, h = t->h;
	if (tiled) {
		w = one(t, &tags->tile_w, 0);
		h = one(t, &tags->tile_h, 0);
		if (t->compression == TIFF_THUNDER)
			return 422;
	}
	else {
		/* A strip isn't higher than the picture. */
		const uint32_t rows = one(t, &tags->strip_rows, h);
		if (!rows)
			return 422;
		h = rows < h ? rows : h;
	}
	if (!w || !h || w == UINT32_MAX || h == UINT32_MAX)
		return 422;
	if (w > 1 << 20 || h > 1 << 20 || (uint64_t) w * t->bits * (t->planar ? 1 : t->samples) / 8 > TIFF_MOST_ROW)
		return 413;
	t->tiled = tiled;
	t->part_w = w;
	t->part_h = h;
	if (is_predicted(t) && t->across_y > 1 && !has_shared_prediction(t))
		return 422;
	t->columns = (t->w + t->part_w - 1) / t->part_w;
	t->rows = (t->h + t->part_h - 1) / t->part_h;
	/* Some files use the tags for strips although they have tiles. */
	t->places = tags->tile_places.count && (tiled || !tags->strip_places.count) ? tags->tile_places : tags->strip_places;
	t->sizes = tags->tile_sizes.count && (tiled || !tags->strip_sizes.count) ? tags->tile_sizes : tags->strip_sizes;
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
	const uint32_t w = one(t, &tags.width, 0), h = one(t, &tags.height, 0);
	if (!w || !h || w == UINT32_MAX || h == UINT32_MAX)
		return 422;
	/* An unsupported kind counts before a large size. */
	t->w = w < 65536 ? w : 65536;
	t->h = h < 65536 ? h : 65536;
	const uint32_t compression = one(t, &tags.compression, TIFF_PLAIN);
	if (compression == UINT32_MAX)
		return 422;
	if (!known_compression(compression))
		return 415;
	t->compression = compression;
	const uint32_t samples = one(t, &tags.samples, compression == TIFF_OLD_JPEG && one(t, &tags.colors, 6) >= 2 ? 3 : 1);
	const uint32_t planar = one(t, &tags.planar, 1), orientation = one(t, &tags.orientation, 1);
	if (!samples || samples > 65535 || planar < 1 || planar > 2)
		return 422;
	t->samples = samples;
	t->planar = planar == 2 && samples > 1;
	t->orientation = orientation >= 1 && orientation <= 8 ? orientation : 1;
	t->reversed = one(t, &tags.fill_order, 1) == 2;
	t->predictor = one(t, &tags.predictor, 1);
	t->fax_options = one(t, &tags.fax3, 0);
	if ((status = read_depth(t, &tags)) || (status = read_colors(t, &tags)) || (status = read_alpha(t, &tags)) ||
		(status = check_depth(t)) || (status = check_compression(t)) || (status = read_sharing(t, &tags)))
		return status;
	if (w > 8192 || h > 8192)
		return 413;
	if ((status = read_parts(t, &tags)))
		return status;
	t->palette = tags.palette;
	t->luma = tags.luma;
	t->black_white = tags.black_white;
	t->white = tags.white;
	if (type_size(tags.profile.type) == 1)
		t->profile = tags.profile;
	t->tables = tags.jpeg_tables;
	t->stream = tags.stream;
	t->stream_size = tags.stream_size;
	t->restart = tags.restart;
	t->old_tables[0] = tags.old_q;
	t->old_tables[1] = tags.old_dc;
	t->old_tables[2] = tags.old_ac;
	return 0;
}
