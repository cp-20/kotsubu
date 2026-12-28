/* jpeg-writer.c: libjpeg reads the files. Then each level has to be the right
 * one for the exact transform of samples that stand for the pixels, as
 * proofs/Spec/Lossy.lean says. */
#include "../jpeg-writer.h"
#include "check.h"
#define JPEG_INTERNALS
#include <jpeglib.h>
#include <setjmp.h>

enum Kind { FLAT, SMOOTH, DRAWING, BLACK_AND_WHITE, NOISE, SPARSE, WAVES, RED, EDGES, GRAY, NEARLY_GRAY, FEW_COLORS, PATCHES, STRIPES, KINDS, EACH_WAVE };

/* The writer in other-cpu.c */
int other_jpeg_write(const JpegSettings *s, uint8_t *pixels, Output *out);
int other_jpeg_write_planes(const JpegSettings *s, const uint8_t *planes, Output *out);

/* The samples of the writer for a copy of the pixels, see other-cpu.c, too */
void jpeg_samples(const JpegSettings *s, uint8_t *pixels, uint8_t *const planes[3], int8_t *beyond);

static long pictures, large_levels;
static Error samples[2], strengths[2];     /* for colors with the full size, and with half of it */

static uint8_t
value_at(enum Kind kind, int x, int y, int channel, unsigned base)
{
	switch (kind) {
	case FLAT: return base >> 8 * channel;
	case SMOOTH: return 128 + 100 * sin((x + (channel + 1) * 0.3 * y) * (1 + (base & 7)) / 40 + channel) + some(1 + (base >> 3 & 7));
	case DRAWING: return ((x >> 3) + (y >> 2) & 3) * 80 + (x * y % 23 < 3 ? channel * 7 : 0);
	case BLACK_AND_WHITE: return 255 * some(2);
	case SPARSE: return some(300) ? base >> 8 * channel : some(256);
	/* Strong levels in one color and weak ones in the other, so one code for both is too long */
	case RED: return channel == 2 ? some(256) : 128;
	/* Noise without colors, with colors that are hardly different from gray, and with one in a thousand pixels */
	case GRAY: case NEARLY_GRAY: case FEW_COLORS: {
		const unsigned number = (x * 7919u + y * 104729u + base) * 2654435761u >> 7, gray = 1 + number % 254;
		return kind == NEARLY_GRAY ? gray + some(3) - 1 : kind == FEW_COLORS && number % 1009 == 0 ? 127 * channel : gray;
	}
	/* Lines of two to four colors, which are often dark or strong */
	case STRIPES: {
		static const uint8_t LEVELS[] = { 0, 255, 9, 176 };
		const unsigned line = (base & 1 ? x : y) % (2 + base / 2 % 3);
		return LEVELS[(base * (6 * line + 2 * channel + 3) >> 9) % 4];
	}
	/* Small areas of a few colors: any, pure, dark or gray ones, such with differences that just count
	 * as large, or some that are almost white */
	case PATCHES: {
		const unsigned size = 1 + (base >> 3) % 6, area = x / size * 7 + y / size * 13, number = (area * area + (base >> 6 & 255)) / 11 % 5;
		const unsigned any = (base | 1) * (3 * number + channel + 1) * 2654435761u >> 24, same = (base | 1) * (number + 1) * 2654435761u >> 24;
		switch (base % 8) {
		case 0: return 255 * (any & 1);
		case 1: return any % 40;
		case 2: return 128 + any % 24;
		case 3: return channel ? 128 : 128 + 47 * (same % 3 > 0) + same % 3;
		case 4: return 128 + (1 - channel) * (int) (same % 49);
		case 5: return number < 2 ? 239 + (any & 1) : any;
		case 6: return number < 2 ? 255 : any;
		default: return any;
		}
	}
	/* The largest strengths that are possible */
	case WAVES: return cos((2 * (x & 7) + 1) * (base & 7) * M_PI / 16) * cos((2 * (y & 7) + 1) * (base >> 3 & 7) * M_PI / 16) >= 0 ? 255 : 0;
	/* White or black with some gray, block by block. The levels of the first block would make it
	 * too bright at quality 5 if all of its white samples went behind white. */
	case EDGES: {
		static const uint8_t FIRST[8] = { 0xfa, 0x79, 0x7e, 0xf6, 0x7f, 0x7e, 0xf6, 0xbb };
		const unsigned block = ((x >> 3) * 73u + (y >> 3) * 179u + base) * 2654435761u >> 8;
		const int across = (int) (block >> 1 & 7) - 4, down = (int) (block >> 4 & 7) - 4, from = (int) (block >> 7 & 31) - 16;
		if ((x | y) < 8)
			return FIRST[y] >> (7 - x) & 1 ? 255 : 124;
		return (x & 7) * across + (y & 7) * down > from ? (block & 1 ? 255 : 0) : block >> 12 & 255;
	}
	/* All of them, block by block */
	case EACH_WAVE: return value_at(WAVES, x, y, channel, (x >> 3 & 7) | (y >> 3 & 7) << 3) ^ (base & 1 ? 255 : 0);
	default: return some(256);
	}
}

/* What a file is made of: pixels, or planes with complete blocks of 16 × 16 pixels */
typedef struct {
	size_t size;
	uint8_t *data;
	int is_planes;
} Source;

static Source
draw(int w, int h, enum Kind kind, int opaque)
{
	const size_t size = (size_t) w * h * 4;
	uint8_t *const pixels = malloc(size);
	const unsigned base = some(1 << 24), first = some(3);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			uint8_t *const p = pixels + ((size_t) y * w + x) * 4;
			for (int c = 0; c < 3; c++)
				p[c] = value_at(kind, x, y, c, base);
			/* Nine rows with any alpha, nine opaque ones, and nine with about one translucent pixel in each of them */
			const int part = (y / 9 + first) % 3;
			p[3] = opaque || part == 1 || (part == 2 && some(w)) ? 255 : some(3) ? 0 : some(256);
		}
	return (Source) { size, pixels, 0 };
}

/* The size of a plane, and where it starts */
static size_t
find_plane(const JpegSettings *s, int component, int *stride, int *rows)
{
	const int half = s->halved, w = (s->width + 15) / 16 * 16, h = (s->height + 15) / 16 * 16;
	*stride = component && half ? w / 2 : w;
	*rows = component && half ? h / 2 : h;
	return component ? w * h + (component - 1) * (size_t) *stride * *rows : 0;
}

/* The same for a plane */
static uint8_t
sample_at(enum Kind kind, int x, int y, int component, unsigned base)
{
	if (component && kind >= GRAY && kind <= FEW_COLORS)
		return kind == NEARLY_GRAY ? 127 + some(3) : kind == FEW_COLORS && !some(1000) ? some(256) : 128;
	return value_at(kind, x, y, component, base);
}

/* The last column and row of the picture go on up to the end of the blocks. */
static Source
draw_planes(const JpegSettings *s, enum Kind kind)
{
	int stride, rows;
	const size_t size = find_plane(s, 3, &stride, &rows);
	uint8_t *const planes = malloc(size);
	const unsigned base = some(1 << 24);
	for (int c = 0; c < 3; c++) {
		uint8_t *const plane = planes + find_plane(s, c, &stride, &rows);
		const int per = c && s->halved ? 2 : 1, w = (s->width + per - 1) / per, h = (s->height + per - 1) / per;
		for (int y = 0; y < rows; y++)
			for (int x = 0; x < stride; x++)
				plane[y * stride + x] = y < h && x < w ? sample_at(kind, x, y, c, base) : plane[smaller(y, h - 1) * stride + smaller(x, w - 1)];
	}
	return (Source) { size, planes, 1 };
}

/* ---- What the file should have ---- */

/* Planes of exact samples, and those which the writer has to use, with whole blocks */
typedef struct {
	int w, h;
	int *samples;
	int8_t *beyond;     /* how far each of these should be behind white (above 0) or black (below 0), or NULL */
} Plane;

/* Like the writer: a * b / 2^15, rounded */
static int
times(int a, int b)
{
	return (a * b + 16384) >> 15;
}

/* All samples of a pixel */
static int
color(const int sum[3], int component)
{
	const int b = sum[0] << 7, g = sum[1] << 7, r = sum[2] << 7;
	const int y = g + times(r - g, 9798) + times(b - g, 3735);
	return component == 0 ? (y + 64) >> 7 : smaller((times(component == 1 ? b - y : r - y, component == 1 ? 18492 : 23372) + 16448) >> 7, 255);
}

/* Those of some pixels: weights with 15 bits, and rounded once */
static int
weigh(const int sum[3], const int weights[3], int middle, int shift)
{
	const int v = (int) floor(ldexp((double) weights[0] * sum[0] + (double) weights[1] * sum[1] + (double) weights[2] * sum[2] + middle, -shift));
	return smaller(v, 255);
}

/* Of blue, green and red, times 2^15 */
static const int WEIGHTS[3][3] = { { 3735, 19235, 9798 }, { 16384, -10855, -5529 }, { -2664, -13720, 16384 } };

/* From pixels, these are the usual samples: colors are plain means. */
static Plane
make_plane(const JpegSettings *s, const Source *source, int component)
{
	const uint8_t *const pixels = source->data;
	const int w = s->width, h = s->height, halved = s->halved, per = halved && component ? 2 : 1;
	Error *const e = &samples[per == 2];
	const int half = per == 2, across = (w + 8 * per - 1) / (8 * per) * 8, rows = (h + per - 1) / per, columns = (w + per - 1) / per;
	Plane p = { across, (rows + 7) / 8 * 8, NULL, NULL };
	const size_t start = source->is_planes ? find_plane(s, component, &p.w, &p.h) : 0;
	p.samples = malloc((size_t) p.w * p.h * sizeof(int));
	if (source->is_planes) {
		for (int i = 0; i < p.w * p.h; i++)
			p.samples[i] = source->data[start + i];
		return p;
	}
	for (int y = 0; y < p.h; y++)
		for (int x = 0; x < p.w; x++) {
			int sum[3] = { 0 };
			for (int i = 0; i < per * per; i++) {
				/* The last sample goes on, and not the last pixel. */
				const int from_x = smaller(per * smaller(x, columns - 1) + i % per, w - 1), from_y = smaller(per * smaller(y, rows - 1) + i / per, h - 1);
				const uint8_t *const at = pixels + ((size_t) from_y * w + from_x) * 4;
				for (int c = 0; c < 3; c++)
					sum[c] += lround((at[c] * at[3] + 255. * (255 - at[3])) / 255);
			}
			const int all = per * per, middle = component ? 255 * 16512 * all : 255 * 64;
			const int got = halved ? weigh(sum, WEIGHTS[component], middle, half ? 17 : 15) : color(sum, component);
			const double b = (double) sum[0] / all, g = (double) sum[1] / all, r = (double) sum[2] / all;
			const double bright = 0.299 * r + 0.587 * g + 0.114 * b;
			const double exact = component == 0 ? bright : component == 1 ? 128 + (b - bright) / 1.772 : 128 + (r - bright) / 1.402;
			add_error(e, got - exact);
			p.samples[y * p.w + x] = got;
		}
	return p;
}

/* Wave k at place x */
static double
wave_at(int k, int x)
{
	static double wave[8][8];
	if (!wave[0][0])
		for (int i = 0; i < 64; i++)
			wave[i / 8][i % 8] = (i / 8 ? 0.5 : sqrt(0.125)) * cos((2 * (i % 8) + 1) * (i / 8) * M_PI / 16);
	return wave[k][x];
}

/* ---- Colors for 2 x 2 pixels, one pixel after the other ---- */

static long sharp_squares, usual_squares, large_squares, tied_squares, close_squares, flat_pixels, beyond_samples, beyond_blocks, beyond_kept;
static Error lights;

/* Zeros for one of the large buffers below. It is the same one for each picture, because the memory would be full of gaps otherwise. */
static void *
room_for(int which, size_t size)
{
	static void *rooms[7];
	static size_t sizes[7];
	if (size > sizes[which]) {
		free(rooms[which]);
		rooms[which] = malloc(size);
		sizes[which] = size;
	}
	return memset(rooms[which], 0, size);
}

/* Opaque pixels. Behind an edge, the last one goes on. */
typedef struct {
	int w, h;
	uint8_t *pixels;
} Opaque;

static Opaque
put_on_white(const JpegSettings *s, const Source *source)
{
	Opaque o = { s->width, s->height, room_for(0, source->size) };
	for (size_t i = 0; i < source->size; i++)
		o.pixels[i] = lround((source->data[i] * source->data[i | 3] + 255. * (255 - source->data[i | 3])) / 255);
	return o;
}

/* Blue, green or red */
static int
channel_at(const Opaque *o, int x, int y, int c)
{
	return o->pixels[4 * ((y < 0 ? 0 : smaller(y, o->h - 1)) * o->w + (x < 0 ? 0 : smaller(x, o->w - 1))) + c];
}

/* What a decoder adds to the brightness for each color, and the parts of blue, green and red in the luminance */
static const double SHOWN[3][2] = { { 1.772, 0 }, { -0.344136, -0.714136 }, { 0, 1.402 } }, PARTS[3] = { 9 / 128., 92 / 128., 27 / 128. };

/* Have two neighbouring groups of a square very different colors? This only matters in large pictures. */
static int
has_strong_groups(const Plane usual[2], int left, int top)
{
	for (int c = 0; c < 2; c++)
		for (int y = top / 2; y < smaller(top / 2 + 8, usual[c].h); y++)
			for (int x = left / 2; x < smaller(left / 2 + 8, usual[c].w); x++) {
				const int *const p = usual[c].samples + y * usual[c].w + x;
				if ((x % 8 && abs(p[0] - p[-1]) > 48) || (y % 8 && abs(p[0] - p[-usual[c].w]) > 48))
					return 1;
			}
	return 0;
}

/* Has some group of 2 x 2 pixels in a square very different colors? Pixels in columns 0, 1, 8 and 9 are compared with those below them,
 * and pixels in rows 0, 4, 8 and 12 with those on their right. Behind an edge of the picture, the last pixel goes on. */
static int
has_mixed_group(const Opaque *o, int left, int top)
{
	for (int y = top; y < smaller(top + 16, o->h); y += 2)
		for (int x = left; x < left + 16; x++)
			for (int down = 0; down < 2; down++) {
				if (down ? x % 8 > 1 : x % 2 || y % 4)
					continue;
				/* Half of how much more blue or red there is than green */
				for (int c = 0; c < 3; c += 2)
					if (abs((channel_at(o, x, y, c) - channel_at(o, x, y, 1) + 256) / 2 -
						(channel_at(o, x + !down, y + down, c) - channel_at(o, x + !down, y + down, 1) + 256) / 2) > 28)
						return 1;
			}
	return 0;
}

/* The pixels of a group: how much of each channel they have together (by_light: twice the root of the sum of its squares). Behind an edge, the
 * last pixels go on. */
static void
sums_of(const Opaque *o, int column, int row, int by_light, double sums[3])
{
	for (int c = 0; c < 3; c++) {
		sums[c] = 0;
		for (int k = 0; k < 4; k++)
			sums[c] += pow(channel_at(o, 2 * column + k % 2, 2 * row + k / 2, c), 1 + by_light);
		if (by_light)
			sums[c] = 2 * sqrt(sums[c]);
	}
}

/* Its color from its plain mean or from the mean of its light, in eighths of a level, with half a level to round */
static int
eighths_of(const Opaque *o, int column, int row, const int weights[3], int by_light)
{
	double sums[3], sum = 4 * 255 * 16512;
	sums_of(o, column, row, by_light, sums);
	for (int c = 0; c < 3; c++)
		sum += weights[c] * floor(sums[c] + 0.5);
	return floor(sum / (1 << 14));
}

/* The squares of how far both of these are from gray, times 16 */
static void
find_strength(const Opaque *o, int column, int row, double far[2])
{
	for (int by_light = 0; by_light < 2; by_light++) {
		double sums[3];
		sums_of(o, column, row, by_light, sums);
		const double gray = 0.114 * sums[0] + 0.587 * sums[1] + 0.299 * sums[2];
		far[by_light] = pow((sums[0] - gray) / 1.772, 2) + pow((sums[2] - gray) / 1.402, 2);
	}
}

/* The one of both with more color, so that is farther from gray, less 128 */
static int
tint_of(const Opaque *o, int column, int row, const int weights[3])
{
	double far[2];
	find_strength(o, column, row, far);
	return (eighths_of(o, column, row, weights, far[1] > far[0]) >> 3) - 128;
}

/* Is one of the groups in and around a square about as far from gray by both means, so that rounding could decide, but with different colors? Then
 * the square keeps the usual samples. close: the writer's floats have 24 digits, so it could also see the opposite. */
static int
has_ties(const Opaque *o, int left, int top, int *close)
{
	int tied = 0;
	*close = 0;
	for (int i = 0; i < 100; i++) {
		const int x = left / 2 + i % 10 - 1, y = top / 2 + i / 10 - 1;
		double far[2];
		find_strength(o, x, y, far);
		const double apart = hypot(eighths_of(o, x, y, WEIGHTS[1], 0) - eighths_of(o, x, y, WEIGHTS[1], 1), eighths_of(o, x, y, WEIGHTS[2], 0) - eighths_of(o, x, y, WEIGHTS[2], 1));
		const double difference = fabs(far[1] - far[0]), doubt = 4 * 0.02 * sqrt(2 * (far[0] + far[1])), least = 2e-6 * (far[0] + far[1]);
		*close |= apart > 0 && difference < least;
		if (apart <= 8 * 6)
			continue;
		tied |= difference <= doubt;
		*close |= fabs(difference - doubt) < least;
	}
	return tied;
}

/* These colors for all groups */
static Plane
find_tints(const Opaque *o, int c)
{
	Plane p = { (o->w + 1) / 2, (o->h + 1) / 2, NULL, NULL };
	p.samples = room_for(c, sizeof(int) * p.w * p.h);
	for (int i = 0; i < p.w * p.h; i++)
		p.samples[i] = tint_of(o, i % p.w, i / p.w, WEIGHTS[c]);
	return p;
}

static int
tint_at(const Plane *p, int x, int y)
{
	return p->samples[(y < 0 ? 0 : smaller(y, p->h - 1)) * p->w + (x < 0 ? 0 : smaller(x, p->w - 1))];
}

/* Do all pixels of the groups around this one have its color? */
static int
is_flat(const Opaque *o, int x, int y)
{
	for (int k = 0; k < 36; k++)
		for (int c = 0; c < 3; c++)
			if (channel_at(o, (x & ~1) + k % 6 - 2, (y & ~1) + k / 6 - 2, c) != channel_at(o, x, y, c))
				return 0;
	return 1;
}

/* The brightness with which a smooth decoder shows the luminance of a pixel. more is added below the root. */
static double
light_of(const Opaque *o, const Plane tints[2], int x, int y, double usual, double more)
{
	const int i = x / 2, j = y / 2, beside = x & 1 ? i + 1 : i - 1, other = y & 1 ? j + 1 : j - 1;
	double mixed[2], m = 0, squares = 0, luminance = 0;
	int other_tint = 0;
	for (int c = 0; c < 2; c++) {
		const int *const k = WEIGHTS[c + 1];
		const Plane *const t = &tints[c];
		mixed[c] = (9 * tint_at(t, i, j) + 3 * tint_at(t, beside, j) + 3 * tint_at(t, i, other) + tint_at(t, beside, other)) / 16.;
		const double own = ((double) channel_at(o, x, y, 0) * k[0] + channel_at(o, x, y, 1) * k[1] + channel_at(o, x, y, 2) * k[2]) / (1 << 15);
		other_tint |= own - mixed[c] < -1 || own - mixed[c] >= 1;
	}
	if (!other_tint)
		return usual;
	for (int c = 0; c < 3; c++) {
		const double added = SHOWN[c][0] * mixed[0] + SHOWN[c][1] * mixed[1];
		luminance += PARTS[c] * channel_at(o, x, y, c) * channel_at(o, x, y, c);
		m += PARTS[c] * added;
		squares += PARTS[c] * added * added;
	}
	/* The mean of (gray + added)^2 is (gray + m)^2 + squares - m^2. */
	return fmin(270, fmax(-15, sqrt(fmax(0, luminance - squares + m * m + more)) - m));
}

/* Compare the writer's samples with these, and take them over. Before, planes have the usual samples. */
static const char *
use_samples(const JpegSettings *s, const Source *source, Plane *planes)
{
	const Opaque o = put_on_white(s, source);
	const int w = (s->width + 15) / 16 * 16, h = (s->height + 15) / 16 * 16;
	const Plane tints[2] = { find_tints(&o, 1), find_tints(&o, 2) };
	uint8_t *const copy = malloc(source->size), *const got[3] = { room_for(3, w * h), room_for(4, w * h / 4), room_for(5, w * h / 4) };
	memcpy(copy, source->data, source->size);
	int8_t *const beyond = room_for(6, w * h);
	jpeg_samples(s, copy, got, beyond);
	planes[0].beyond = malloc((size_t) planes[0].w * planes[0].h);
	const char *wrong = NULL;
	int *const usual[3] = { planes[0].samples, planes[1].samples, planes[2].samples };
	const Plane colors[2] = { planes[1], planes[2] };
	const int large = s->width * s->height > LARGE_JPEG;
	for (int c = 0; c < 3; c++)
		planes[c].samples = malloc((size_t) planes[c].w * planes[c].h * sizeof(int));
	for (int i = 0; i < w / 16 * (h / 16); i++) {
		const int left = i % (w / 16) * 16, top = i / (w / 16) * 16;
		const int mixed = (!large || has_strong_groups(colors, left, top)) && has_mixed_group(&o, left, top);
		int close = 0;
		const int uneven = mixed && !has_ties(&o, left, top, &close);
		tied_squares += mixed && !uneven;
		close_squares += close;
		large_squares += uneven && large;
		sharp_squares += uneven;
		usual_squares += !uneven;
		for (int c = 0; c < 3; c++)
			for (int y = c ? top / 2 : top; y < smaller(planes[c].h, c ? top / 2 + 8 : top + 16); y++)
				for (int x = c ? left / 2 : left; x < smaller(planes[c].w, c ? left / 2 + 8 : left + 16); x++) {
					const int at = y * planes[c].w + x, sample = got[c][y * (c ? w / 2 : w) + x];
					const int px = smaller(x, s->width - 1), py = smaller(y, s->height - 1);
					planes[c].samples[at] = sample;
					if (!c)
						planes[0].beyond[at] = beyond[y * w + x];
					if (close)
						continue;
					if (!uneven ? sample != usual[c][at] : c && sample != tint_at(&tints[c - 1], x, y) + 128)
						wrong = "a sample";
					if (!uneven || c)
						continue;
					if (is_flat(&o, px, py)) {
						flat_pixels++;
						if (sample != usual[0][at])
							wrong = "the brightness of a flat area";
					}
					/* The writer has whole weights for what it subtracts from the luminance. That changes it by at most 0.33,
					 * which matters where almost nothing is left, and floats by less than 0.02. */
					const double want = light_of(&o, tints, px, py, usual[0][at], 0);
					const double least = light_of(&o, tints, px, py, usual[0][at], -0.35), most = light_of(&o, tints, px, py, usual[0][at], 0.35);
					/* Where it is behind white or black, the sample is white or black, and the rest is beside it. */
					const double all = sample + beyond[y * w + x];
					if (beyond[y * w + x] && sample != (beyond[y * w + x] > 0 ? 255 : 0))
						wrong = "a sample behind white or black";
					beyond_samples += beyond[y * w + x] != 0;
					/* Rounding goes towards 0, also behind black. */
					const int black = all <= 0 && most < 0;
					if (want != usual[0][at] && !black)
						add_error(&lights, all - want);
					if (all < least - (least != usual[0][at]) * 0.51 || all > most + (most != usual[0][at]) * (black ? 1.51 : 0.51))
						wrong = "a sharp sample";
				}
	}
	for (int c = 0; c < 3; c++)
		free(usual[c]);
	free(copy);
	return wrong;
}

/* A picture with two very different colors, one above or on the left of the other: along the border, all samples are the same. So they don't depend
 * on where squares begin, and on whether the last ones are complete. */
static void
check_lines(void)
{
	static const uint8_t COLORS[][2][4] = { { { 96, 220, 0, 255 }, { 160, 32, 0, 255 } }, { { 32, 32, 224, 255 }, { 16, 16, 16, 255 } }, { { 255, 255, 255, 255 }, { 255, 0, 0, 255 } } };
	static uint8_t pixels[48 * 48 * 4], planes[3][48 * 48];
	for (int i = 0; i < 16 * 16 * 2; i++) {
		const int w = 33 + i % 16, h = 33 + i / 16 % 16, down = i / 256;
		for (int border = 1; border < (down ? h : w); border++) {
			for (int k = 0; k < w * h; k++)
				memcpy(pixels + 4 * k, COLORS[border % 3][(down ? k / w : k % w) >= border], 4);
			jpeg_samples(&(JpegSettings) { .width = w, .height = h, .quality = 80, .halved = 1, .progressive = 1 }, pixels, (uint8_t *[]) { planes[0], planes[1], planes[2] }, NULL);
			int wrong = 0;
			for (int c = 0; c < 3; c++)
				for (int y = 0; y < (c ? (h + 1) / 2 : h); y++)
					for (int x = 0; x < (c ? (w + 1) / 2 : w); x++)
						wrong += planes[c][y * (c ? 24 : 48) + x] != planes[c][down ? y * (c ? 24 : 48) : x];
			if (wrong)
				fail("%d x %d pixels with another color from %s %d on: samples change along the border", w, h, down ? "row" : "column", border);
		}
	}
}

/* The strength of all 64 waves (T.81, A.3.3) */
static void
transform(const Plane *p, int left, int top, double *out)
{
	double rows[8][8] = { 0 };
	for (int y = 0; y < 8; y++)
		for (int u = 0; u < 8; u++)
			for (int x = 0; x < 8; x++)
				rows[y][u] += (p->samples[(top + y) * p->w + left + x] - 128) * wave_at(u, x);
	for (int v = 0; v < 8; v++)
		for (int u = 0; u < 8; u++) {
			out[8 * v + u] = 0;
			for (int y = 0; y < 8; y++)
				out[8 * v + u] += rows[y][u] * wave_at(v, y);
		}
}

/* ---- What it has ---- */

typedef struct {
	struct jpeg_error_mgr manager;
	jmp_buf stop;
	char text[JMSG_LENGTH_MAX];
} Errors;

static void
give_up(j_common_ptr c)
{
	Errors *const e = (Errors *) c->err;
	e->manager.format_message(c, e->text);
	longjmp(e->stop, 1);
}

/* Warnings are errors here. */
static void
hear(j_common_ptr c, int level)
{
	if (level < 0)
		give_up(c);
}

/* How much brighter or darker a square may get: 1 level, and 0.1 more for each step of the quality below 100, but at least 1.5 */
static double
allowance(int quality)
{
	return fmax(1.5, 1 + (100 - quality) / 10.);
}

/* The steps of the standard (T.81, tables K.1 and K.2) for a quality. They aren't rounded. */
static uint16_t standard[2][64];
static double
standard_step(int color, int k, int quality)
{
	return fmin(255, fmax(1, standard[color][k] * (quality < 50 ? 50. / quality : 2 - quality / 50.)));
}

/* Our tables with libjpeg's meaning of a quality. proofs/Spec/Lossy.lean has the same ones. */
static void
usual_steps(int quality, int halved, uint16_t steps[2][64])
{
	static const unsigned STEPS[3][64] = {
		{
			49, 59, 76, 98, 121, 141, 153, 151, 59, 72, 89, 109, 130, 147, 156, 151,
			76, 89, 106, 125, 144, 159, 166, 159, 98, 109, 125, 143, 161, 175, 180, 173,
			121, 130, 144, 161, 178, 191, 197, 189, 141, 147, 159, 175, 191, 205, 212, 206,
			153, 156, 166, 180, 197, 212, 221, 219, 151, 151, 159, 173, 189, 206, 219, 222,
		},
		{
			45, 54, 72, 91, 111, 135, 163, 199, 54, 71, 89, 108, 127, 148, 172, 204,
			72, 89, 107, 123, 139, 156, 177, 205, 91, 108, 123, 136, 149, 163, 180, 203,
			111, 127, 139, 149, 158, 168, 182, 202, 135, 148, 156, 163, 168, 175, 186, 204,
			163, 172, 177, 180, 182, 186, 195, 212, 199, 204, 205, 203, 202, 204, 212, 230,
		},
		{
			36, 70, 97, 122, 141, 158, 173, 194, 70, 95, 117, 133, 145, 156, 169, 192,
			97, 117, 131, 139, 146, 155, 171, 203, 122, 133, 139, 143, 148, 159, 184, 214,
			141, 145, 146, 148, 156, 175, 214, 214, 158, 156, 155, 159, 175, 211, 214, 214,
			173, 169, 171, 184, 214, 214, 214, 214, 194, 192, 203, 214, 214, 214, 214, 214,
		},
	};
	struct jpeg_error_mgr errors;
	struct jpeg_compress_struct c;
	c.err = jpeg_std_error(&errors);
	jpeg_create_compress(&c);
	c.in_color_space = JCS_RGB;
	c.input_components = 3;
	jpeg_set_defaults(&c);
	jpeg_set_linear_quality(&c, 100, TRUE);
	for (int i = 0; i < 2; i++) {
		memcpy(standard[i], c.quant_tbl_ptrs[i]->quantval, sizeof(standard[i]));
		const int whole = i && !halved, percent = jpeg_quality_scaling(quality);
		const double times = whole ? (percent + 1.4) / 200 : !i && quality >= 90 ? (0.9 * percent + 1.6) / 400 : (percent + 3) / 400.;
		unsigned table[64];
		for (int k = 0; k < 64; k++)
			table[k] = (unsigned) floor(STEPS[i ? 1 + whole : 0][k] * times + 0.5 + 1e-9);
		/* None is far above that of the standard, which are libjpeg's own. */
		table[0] = smaller(table[0], whole ? 151 : 152);
		for (int k = 0; k < 64; k++)
			table[k] = smaller(table[k], (int) floor(standard_step(i, k, quality) + (whole ? 1.5 : 5) * allowance(quality) + 1e-9));
		jpeg_add_quant_table(&c, i, table, 100, TRUE);
		memcpy(steps[i], c.quant_tbl_ptrs[i]->quantval, 64 * sizeof(uint16_t));
	}
	jpeg_destroy_compress(&c);
}

/* Planes whose waves are nearly all halfway between two levels, or just small enough to be left out. No square loses more. */
static Source
draw_losing(const JpegSettings *s)
{
	int stride, rows;
	uint16_t steps[2][64];
	usual_steps(s->quality, s->halved, steps);
	const size_t size = find_plane(s, 3, &stride, &rows);
	uint8_t *const planes = malloc(size);
	for (int c = 0; c < 3; c++) {
		uint8_t *const plane = planes + find_plane(s, c, &stride, &rows);
		for (int y = 0; y < rows; y += 8)
			for (int x = 0; x < stride; x += 8) {
				double strengths[64];
				const int kind = some(4);
				for (int k = 0; k < 64; k++) {
					const double part = kind == 0 ? 0.49 : (kind == 1 ? 0.49 : kind == 2 || some(4) ? 0.49 + 0.1 * (k / 8 + k % 8) / 14 : 0.61 + 0.1 * (k / 8 + k % 8) / 14);
					strengths[k] = (some(2) ? 1 : -1) * steps[c > 0][k] * (k && kind != 1 ? part : part + some(2));
				}
				for (int i = 0; i < 64; i++) {
					double value = 128;
					for (int k = 0; k < 64; k++)
						value += strengths[k] * wave_at(k % 8, i % 8) * wave_at(k / 8, i / 8);
					plane[(y + i / 8) * stride + x + i % 8] = lround(fmin(255, fmax(0, value)));
				}
			}
	}
	return (Source) { size, planes, 1 };
}

/* White and black samples can go behind these. Which values did the writer take? See jpeg-behind.h. */
int jpeg_behind(const uint8_t *samples, const int8_t *beyond, int quality, int8_t *behind);
static long pushed_blocks, dropped_levels;
static double most_lost;

/* The strengths for which the levels of this block stand. Returns whether samples went behind white or black, and 2 if they went as far as they should. */
static int
wanted_strengths(const Plane *p, int left, int top, int bright, int quality, double *out)
{
	transform(p, left, top, out);
	uint8_t samples[64];
	int8_t behind[64], beyond[64];
	int edges = 0, far = 0;
	for (int i = 0; i < 64; i++) {
		samples[i] = p->samples[(top + i / 8) * p->w + left + i % 8];
		edges += samples[i] == 0 || samples[i] == 255;
		beyond[i] = bright && p->beyond ? p->beyond[(top + i / 8) * p->w + left + i % 8] : 0;
		far |= beyond[i];
	}
	if (!bright || !edges)
		return 0;
	const int is_far = jpeg_behind(samples, far ? beyond : NULL, quality, behind);
	beyond_blocks += far != 0;
	beyond_kept += is_far;
	int other[64], any = 0;
	for (int i = 0; i < 64; i++) {
		any |= behind[i];
		if (behind[i] && !(samples[i] == 255 ? behind[i] > 0 && behind[i] <= 15 : samples[i] == 0 && behind[i] < 0 && behind[i] >= -15))
			fail("a sample behind white or black");
		other[i] = samples[i] + behind[i];
	}
	pushed_blocks += any != 0;
	transform(&(Plane) { 8, 8, other, NULL }, 0, 0, out);
	return is_far ? 2 : any != 0;
}

/* A wave may lose half a step of the standard, but not more than it has. What do the waves of this square lose beyond that? The root of
 * the mean square, as a part of the limit. That is 1.75 allowances, less 1.54: a decoder rounds by up to 0.5, and samples are up to
 * 0.52 from the exact ones, which counts for the picture and for the error. */
static double
lost_too_much(const double *exact, const double *strengths, int color, int quality)
{
	double sum = 0;
	for (int k = 0; k < 64; k++) {
		const double may = k ? fmin(fabs(exact[k]), standard_step(color, k, quality) / 2) : 0;
		sum += pow(fmax(0, fabs(strengths[k] - exact[k]) - may), 2);
	}
	return sqrt(sum / 64) / (1.75 * allowance(quality) - 1.54);
}

/* Is this square of brightness right, though some of its samples went behind white or black? What a
 * decoder shows as white may stand for each value from 255 on, and black for each one up to 0. So
 * some values between those of the levels and those without everything behind white and black have to
 * be right: the mean isn't off by more than the allowance, and the waves don't lose too much. The
 * writer takes at most 15 of what is behind, so these values count, too. If samples went as far as they
 * should, these are the right values. A decoder can't show how far white and black are behind these. */
static int
is_right_behind(const Plane *p, int left, int top, int is_far, const int16_t *levels, const uint16_t *steps, int quality)
{
	double exact[64], strengths[64];
	int samples[64], right[64];
	for (int i = 0; i < 64; i++) {
		const int at = (top + i / 8) * p->w + left + i % 8;
		right[i] = p->samples[at] + (is_far ? p->beyond[at] : 0);
	}
	transform(&(Plane) { 8, 8, right, NULL }, 0, 0, exact);
	for (int part = 0; part <= 32; part++) {
		/* 32 times each value, because planes have whole numbers. The transform takes 128 away. */
		for (int i = 0; i < 64; i++) {
			double value = 128;
			for (int k = 0; k < 64; k++)
				if (levels[k])
					value += levels[k] * steps[k] * wave_at(k % 8, i % 8) * wave_at(k / 8, i / 8);
			const double shown = value >= 255 ? fmax(255, right[i]) : value <= 0 ? fmin(0, right[i]) : value;
			const double behind = value - shown, taken = part > 16 ? fmax(-15, fmin(15, behind)) : behind;
			samples[i] = lround(32 * (value - taken * (part > 16 ? part - 16 : part) / 16 - 128)) + 128;
		}
		transform(&(Plane) { 8, 8, samples, NULL }, 0, 0, strengths);
		for (int k = 0; k < 64; k++)
			strengths[k] /= 32;
		if (fabs(strengths[0] - exact[0]) <= 8 * (allowance(quality) - 1.02) && lost_too_much(exact, strengths, 0, quality) <= 1)
			return 1;
	}
	return 0;
}

/* Without an array, the file doesn't have this component, which is as if it had no levels. */
static const char *
check_component(struct jpeg_decompress_struct *c, jvirt_barray_ptr array, int i, const Plane *p, const uint16_t *steps, int quality, int halved, Error *e)
{
	const jpeg_component_info *const info = &c->comp_info[i];
	if (array && memcmp(info->quant_table->quantval, steps, 64 * sizeof(*steps)))
		return "the steps";
	static JBLOCK nothing[8192 / 8];
	const int per = i && halved ? 16 : 8, across = (c->image_width + per - 1) / per, down = (c->image_height + per - 1) / per;
	if (array && (across != (int) info->width_in_blocks || down != (int) info->height_in_blocks))
		return "the number of blocks";
	for (int y = 0; y < down; y++) {
		const JBLOCKROW row = array ? c->mem->access_virt_barray((j_common_ptr) c, array, y, 1, FALSE)[0] : nothing;
		for (int x = 0; x < across; x++) {
			double exact[64];
			const int behind = wanted_strengths(p, 8 * x, 8 * y, !i, quality, exact);
			if (!behind) {
				double strengths[64];
				for (int k = 0; k < 64; k++)
					strengths[k] = row[x][k] * steps[k];
				const double lost = lost_too_much(exact, strengths, !!i, quality);
				most_lost = fmax(most_lost, lost);
				if (lost > 1 || fabs(strengths[0] - exact[0]) > 8 * (allowance(quality) - 1.02))
					return "a square that lost too much";
			} else if (!is_right_behind(p, 8 * x, 8 * y, behind == 2, row[x], steps, quality))
				return "a square with samples behind white or black";
			for (int k = 0; k < 64; k++) {
				const double off = fabs(exact[k] - row[x][k] * steps[k]) - steps[k] / 2.;
				/* Weak levels can be left out, but not the mean, and nothing with steps of 1 and 2. */
				if (k && !row[x][k] && steps[k] >= 3 && off > 0) {
					dropped_levels++;
					if (off > steps[k] / 4. + 0.3)
						return "a level that is left out";
					continue;
				}
				large_levels += abs(row[x][k]) > 127;
				if (k ? abs(row[x][k]) > 1023 : row[x][k] < -1024 || row[x][k] > 1023)
					return "a level";
				if (off > 0 && add_error(e, off) > 0.3) {
					static char text[120];
					snprintf(text, sizeof(text), "level %d of component %d, block %d|%d, place %d: the strength is %.4f, the step %d",
						row[x][k], i, x, y, k, exact[k], steps[k]);
					return text;
				}
			}
		}
	}
	return NULL;
}

/* The marker of the frame tells the process: 0xc0 is baseline, and 0xc2 is progressive. */
static int
frame_marker(const uint8_t *file)
{
	size_t at = 2;
	while (file[at + 1] < 0xc0 || file[at + 1] > 0xc3)
		at += 2 + (file[at + 2] << 8 | file[at + 3]);
	return file[at + 1];
}

static long gray_files;

/* Returns what is wrong with a file, or NULL. */
static const char *
check_file(const uint8_t *file, size_t size, const JpegSettings *s, const Source *source)
{
	static Errors errors;
	struct jpeg_decompress_struct c;
	jpeg_std_error(&errors.manager);
	errors.manager.error_exit = give_up;
	errors.manager.emit_message = hear;
	c.err = &errors.manager;
	Plane planes[3] = { 0 };
	const char *volatile wrong = NULL;
	jpeg_create_decompress(&c);
	if (setjmp(errors.stop))
		wrong = errors.text;
	else {
		const int per = s->halved ? 2 : 1;
		jpeg_save_markers(&c, JPEG_APP0 + 2, 0xffff);
		jpeg_mem_src(&c, file, size);
		jpeg_read_header(&c, TRUE);
		/* Only brightness is enough for a picture without colors, but not in a baseline file, and not with a color profile. */
		const int gray = c.num_components == 1, components = gray ? 1 : 3;
		gray_files += gray;
		if ((int) c.image_width != s->width || (int) c.image_height != s->height || (gray ? !s->progressive || s->profile_size : c.num_components != 3) ||
			c.jpeg_color_space != (gray ? JCS_GRAYSCALE : JCS_YCbCr) || c.data_precision != 8 || !c.saw_JFIF_marker || c.arith_code)
			wrong = "the kind of file";
		/* Small files have a single scan. */
		const int single = !s->progressive || s->width * s->height <= (s->quality <= 80 ? 16384 : 10000);
		if (frame_marker(file) != (single ? 0xc0 : 0xc2))
			wrong = "the process";
		for (int i = 0; i < components && !wrong; i++)
			if (c.comp_info[i].h_samp_factor != (i || gray ? 1 : per) || c.comp_info[i].v_samp_factor != (i || gray ? 1 : per))
				wrong = "the size of the colors";
		JOCTET *profile = NULL;
		unsigned length = 0;
		const int found = jpeg_read_icc_profile(&c, &profile, &length);
		if (!wrong && (found != (s->profile_size > 0) || length != s->profile_size || (found && memcmp(profile, s->profile, length))))
			wrong = "the profile";
		free(profile);
		jvirt_barray_ptr *const arrays = jpeg_read_coefficients(&c);
		uint16_t steps[2][64];
		usual_steps(s->quality, s->halved, steps);
		for (int i = 0; i < 3; i++)
			planes[i] = make_plane(s, source, i);
		if (!wrong && !source->is_planes && s->halved)
			wrong = use_samples(s, source, planes);
		for (int i = 0; i < 3 && !wrong; i++) {
			wrong = check_component(&c, i < components ? arrays[i] : NULL, i, &planes[i], steps[i > 0], s->quality, s->halved, &strengths[s->quality >= 90]);
		}
		jpeg_finish_decompress(&c);
	}
	for (int i = 0; i < 3; i++) {
		free(planes[i].samples);
		free(planes[i].beyond);
	}
	jpeg_destroy_decompress(&c);
	return wrong;
}

/* ---- Codes ---- */

/* The scans of a file, and how it saves codes: scans where colors have the code of brightness for their means and for the
 * other levels, and scans with a code from an earlier one */
typedef struct {
	jpeg_scan_info scans[16];
	int count;
	long means, others, kept;
	int corrections;               /* scans of last bits */
	size_t bytes[2];               /* of the other scans, and of these: see script_of() */
	int limited;                   /* Does a code have 16 bits? */
} Script;
static long shared_means, shared_others, kept_codes;

/* All codes in front of a scan count as one segment, as in our files. Zeros behind bytes of 255 in the data don't count,
 * because their number is a coincidence. */
static Script
script_of(const uint8_t *file)
{
	Script s = { 0 };
	size_t fresh = 0;
	for (size_t at = 2; file[at + 1] != 0xd9;) {
		const uint8_t *const p = file + at + 4;
		if (file[at + 1] == 0xc4) {
			fresh += (fresh ? 0 : 4) + (file[at + 2] << 8 | file[at + 3]) - 2;
			for (const uint8_t *table = p, *const end = p + (file[at + 2] << 8 | file[at + 3]) - 2; table < end;) {
				int symbols = 0;
				for (int i = 1; i <= 16; i++)
					symbols += table[i];
				s.limited |= table[16] > 0;
				table += 17 + symbols;
			}
		}
		const int is_scan = file[at + 1] == 0xda;
		const size_t head = at;
		at += 2 + (file[at + 2] << 8 | file[at + 3]);
		if (!is_scan)
			continue;
		jpeg_scan_info *const scan = &s.scans[s.count++];
		*scan = (jpeg_scan_info) { .comps_in_scan = p[0] };
		for (int i = 0; i < p[0]; i++)
			scan->component_index[i] = p[1 + 2 * i] - 1;
		const uint8_t *const end = p + 1 + 2 * p[0];
		scan->Ss = end[0], scan->Se = end[1], scan->Ah = end[2] >> 4, scan->Al = end[2] & 15;
		s.means += p[0] == 3 && !(p[4] >> 4);
		s.others += p[0] == 3 && end[1] && !(p[4] & 15);
		s.kept += !fresh;
		s.corrections += scan->Ah > 0;
		size_t zeros = 0;
		for (; file[at] != 255 || !file[at + 1]; at++)
			zeros += file[at] == 255;
		s.bytes[scan->Ah > 0] += fresh + (at - head) - zeros;
		fresh = 0;
	}
	return s;
}

/* The scans that libjpeg makes from the same levels. It finds the best codes, for colors either their own or the same as
 * for brightness. */
static Script
usual_script(const uint8_t *file, size_t size, const Script *script, int one_for_means, int one_for_others)
{
	struct jpeg_error_mgr errors;
	struct jpeg_decompress_struct from;
	struct jpeg_compress_struct to;
	uint8_t *made = NULL;
	unsigned long length = 0;
	from.err = to.err = jpeg_std_error(&errors);
	jpeg_create_decompress(&from);
	jpeg_create_compress(&to);
	jpeg_mem_src(&from, file, size);
	jpeg_read_header(&from, TRUE);
	jvirt_barray_ptr *const levels = jpeg_read_coefficients(&from);
	jpeg_copy_critical_parameters(&from, &to);
	to.optimize_coding = TRUE;
	for (int i = 0; i < from.num_components; i++) {
		to.comp_info[i].dc_tbl_no = i && !one_for_means;
		to.comp_info[i].ac_tbl_no = i && !one_for_others;
	}
	if (from.progressive_mode)
		to.scan_info = script->scans, to.num_scans = script->count;
	jpeg_mem_dest(&to, &made, &length);
	jpeg_write_coefficients(&to, levels);
	jpeg_finish_compress(&to);
	jpeg_finish_decompress(&from);
	jpeg_destroy_compress(&to);
	jpeg_destroy_decompress(&from);
	const Script theirs = script_of(made);
	free(made);
	return theirs;
}

/* Our scans never take more bytes than those of libjpeg, except for a few in these cases:
 * - If a code has 16 bits. T.81 shortens longer ones in a way that isn't always the best, so what comes out depends on
 *   the order of equal numbers.
 * - In scans of last bits. There, a run of blocks without new levels ends with each row and after 32 blocks. In libjpeg,
 *   it goes on.
 * - One for a code of two scans, since each of them ends with a whole byte. */
static const char *
check_codes(const uint8_t *file, size_t size, const JpegSettings *s)
{
	const Script script = script_of(file);
	shared_means += script.means;
	shared_others += script.others;
	kept_codes += script.kept;
	if (s->profile_size)
		return NULL;
	const int cuts = script.corrections * ((s->height + 7) / 8) * ((s->width + 255) / 256);
	for (int i = 0; i < 8; i++) {
		const int last = i >> 2;
		const Script usual = usual_script(file, size, &script, i & 1, i >> 1 & 1);
		const size_t more = (last ? cuts : script.kept) + (script.limited || usual.limited ? 1 + usual.bytes[last] / 1000 : 0);
		if (script.bytes[last] > usual.bytes[last] + more) {
			static char text[160];
			snprintf(text, sizeof(text), "%zu bytes in scans%s, but libjpeg needs %zu with %s", script.bytes[last], last ? " of last bits" : "", usual.bytes[last],
				i % 4 == 3 ? "one code for everything" : i % 4 == 2 ? "one code for other levels" : i % 4 ? "one code for means" : "codes for colors");
			return text;
		}
	}
	return NULL;
}

/* ---- */

static uint8_t *
joined(const Output *o)
{
	uint8_t *const all = malloc(o->size);
	size_t at = 0;
	for (const Piece *p = o->first; p; p = p->next) {
		memcpy(all + at, p->data, p->size);
		at += p->size;
	}
	return all;
}

/* The file for a copy of the source, maybe by the writer in other-cpu.c */
static uint8_t *
write_copy(const JpegSettings *s, const Source *source, int other, size_t *size)
{
	uint8_t *const copy = malloc(source->size);
	memcpy(copy, source->data, source->size);
	Output out = { 0 };
	uint8_t *file = NULL;
	if (source->is_planes ? (other ? other_jpeg_write_planes : jpeg_write_planes)(s, copy, &out)
			: (other ? other_jpeg_write : jpeg_write)(s, copy, &out)) {
		*size = out.size;
		file = joined(&out);
	}
	output_clear(&out);
	free(copy);
	return file;
}

static void
check(const JpegSettings *s, enum Kind kind, Source source)
{
	size_t size = 0, other_size = 0;
	uint8_t *const file = write_copy(s, &source, 0, &size);
	const char *wrong = file ? check_file(file, size, s, &source) : "no file";
	if (!wrong && (kind == RED || !some(4)))
		wrong = check_codes(file, size, s);
	/* With less memory, the file is the same. */
	JpegSettings careful = *s;
	careful.careful = !s->careful;
	uint8_t *other = write_copy(&careful, &source, 0, &other_size);
	if (!wrong && (!other || other_size != size || memcmp(other, file, size)))
		wrong = "the file with less memory";
	free(other);
	other = write_copy(s, &source, 1, &other_size);
	if (!wrong && (!other || other_size != size || memcmp(other, file, size)))
		wrong = "the file of another CPU";
	if (wrong)
		fail("%d x %d, quality %d, %s, kind %d%s, profile %zu: %s", s->width, s->height, s->quality, s->progressive ? "progressive" : "baseline",
			kind, source.is_planes ? " as planes" : "", s->profile_size, wrong);
	pictures++;
	free(other);
	free(file);
	free(source.data);
}

/* Pixels of two colors that are equally bright, and gray together. They aren't different enough to keep more color. If they share it, the file is that of a gray
 * picture, at each side and for each number of pixels behind the last whole square. */
static void
check_pairs(int w, int h, int down, int quality)
{
	/* Blue comes first. */
	static const uint8_t COLORS[3][3] = { { 111, 131, 129 }, { 145, 125, 127 }, { 128, 128, 128 } };
	const JpegSettings s = { .width = w, .height = h, .quality = quality, .halved = quality < 90, .progressive = 1 };
	uint8_t *files[2];
	size_t sizes[2] = { 0 };
	for (int gray = 0; gray < 2; gray++) {
		Source source = { (size_t) w * h * 4, malloc((size_t) w * h * 4), 0 };
		for (int i = 0; i < w * h; i++) {
			const int at = down ? i / w : i % w, is_single = at == (down ? h : w) - 1 && at % 2 == 0;
			for (int c = 0; c < 4; c++)
				source.data[4 * i + c] = c == 3 ? 255 : COLORS[gray || is_single ? 2 : at % 2][c];
		}
		files[gray] = write_copy(&s, &source, 0, &sizes[gray]);
		free(source.data);
	}
	if (!files[0] || !files[1] || sizes[0] != sizes[1] || memcmp(files[0], files[1], sizes[0]))
		fail("%d x %d, quality %d: two colors that are gray together don't become gray", w, h, quality);
	free(files[0]);
	free(files[1]);
}

/* The sanitizer keeps freed memory for a while, to notice if somebody still uses it. Its usual 256 MB, with so many sizes, would need more than
 * the 2 GB that a module can have. */
const char *__asan_default_options(void);
const char *
__asan_default_options(void)
{
	return "quarantine_size_mb=32";
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 3000);
	static uint8_t profile[200000];
	for (size_t i = 0; i < sizeof(profile); i++)
		profile[i] = some(256);
	/* Hundreds of levels in a row that aren't new in scans of last bits */
	for (int quality = 95; quality <= 100; quality++)
		check(&(JpegSettings) { .width = 700, .height = 90, .quality = quality, .halved = quality < 90, .progressive = 1 }, BLACK_AND_WHITE, draw(700, 90, BLACK_AND_WHITE, 1));
	/* The strongest waves, with the largest numbers that the transform can have */
	for (int i = 0; i < 32; i++) {
		static const uint8_t QUALITIES[] = { 1, 50, 89, 90, 95, 98, 99, 100 };
		const JpegSettings s = { .width = 128, .height = 128, .quality = QUALITIES[i / 4], .halved = QUALITIES[i / 4] < 90, .progressive = i & 1 };
		check(&s, EACH_WAVE, i & 2 ? draw_planes(&s, EACH_WAVE) : draw(s.width, s.height, EACH_WAVE, 1));
	}
	for (int i = 0; i < 32; i++)
		check(&(JpegSettings) { .width = 90 + i, .height = 70 + i, .quality = 40 + i, .halved = 1, .progressive = 1 }, PATCHES, draw(90 + i, 70 + i, PATCHES, i & 1));
	for (int quality = 60; quality < 100; quality += 5)
		check(&(JpegSettings) { .width = 400, .height = 300, .quality = quality, .halved = quality < 90, .progressive = 1 }, RED, draw(400, 300, RED, 1));
	/* Samples can go so far behind white and black that a block gets another mean. */
	for (int quality = 1; quality <= 100; quality += quality < 10 ? 1 : 6)
		check(&(JpegSettings) { .width = 256, .height = 256, .quality = quality, .halved = quality < 90 }, EDGES, draw(256, 256, EDGES, 1));
	/* Both kinds of colors have to be right for all qualities. */
	for (int i = 0; i < 200; i++) {
		const JpegSettings s = { .width = 128, .height = 128, .quality = 1 + i / 2, .halved = i & 1 };
		check(&s, NOISE, draw_losing(&s));
	}
	/* The last sizes with a single scan, and the first ones with several */
	for (int i = 0; i < 8; i++) {
		static const int SIDES[][2] = { { 128, 128 }, { 113, 145 }, { 100, 100 }, { 73, 137 } };
		const JpegSettings s = { .width = SIDES[i & 3][0], .height = SIDES[i & 3][1], .quality = i & 2 ? 81 : 80, .halved = 1, .progressive = 1 };
		check(&s, i & 4 ? NOISE : DRAWING, draw(s.width, s.height, i & 4 ? NOISE : DRAWING, 1));
	}
	/* Files with brightness only are shorter for all pictures without colors, also at the last size with a single scan. */
	for (int i = 0; i < 400; i++) {
		const int n = i % 100, is_large = i / 100 % 2;
		const JpegSettings s = { .width = is_large ? 137 + n : 1 + n, .height = is_large ? 131 - n / 3 : 1 + n * 7 % 90, .quality = 1 + i * 37 % 100, .halved = i * 37 % 100 < 89, .progressive = 1 };
		const long before = gray_files;
		check(&s, GRAY, i & 1 ? draw_planes(&s, GRAY) : draw(s.width, s.height, GRAY, 1));
		if (gray_files == before)
			fail("%d x %d, quality %d: a picture without colors has some in its file", s.width, s.height, s.quality);
	}
	for (int n = 1; n <= 40; n++)
		for (int quality = 1; quality < 90; quality += 8) {
			check_pairs(n, 16, 0, quality);
			check_pairs(16, n, 1, quality);
		}
	/* Large ones */
	for (int i = 0; i < 2 * KINDS; i++) {
		const JpegSettings s = { .width = i & 1 ? 641 : 330, .height = i & 1 ? 325 : 640, .quality = 20 + 4 * i % 69, .halved = 1, .progressive = 1 };
		check(&s, i / 2, draw(s.width, s.height, i / 2, i % 3));
	}
	/* More than 2^16 tokens of a kind */
	for (int progressive = 0; progressive < 2; progressive++)
		check(&(JpegSettings) { .width = 1200, .height = 700, .quality = 50, .halved = 1, .progressive = progressive }, NOISE, draw(1200, 700, NOISE, 1));
	check_lines();
	/* All sizes up to some MCUs, and random ones */
	for (int i = 0; i < count; i++) {
		const int shape = some(40), quality = some(4) ? 1 + some(100) : 86 + some(15);
		JpegSettings s = {
			.width = i < 40 * 20 ? 1 + i % 40 : 1 + some(shape < 2 ? 2500 : shape < 20 ? 300 : 60),
			.height = i < 40 * 20 ? 1 + i / 40 : 1 + some(shape == 2 ? 1500 : shape < 20 ? 100 : 60),
			.quality = quality, .halved = some(3) ? quality < 90 : some(2), .progressive = some(3) > 0, .effort = some(4) ? EFFORT_BALANCED : EFFORT_SMALL, .careful = some(2),
		};
		if (!some(20)) {
			static const size_t SIZES[] = { 65518, 65519, 65520, 2 * 65519, 2 * 65519 + 1 };
			s.profile = profile;
			s.profile_size = some(2) ? 1 + some(4000) : SIZES[some(5)];
		}
		const enum Kind kind = some(KINDS);
		if (i < 40 * 20 || some(3))
			check(&s, kind, draw(s.width, s.height, kind, some(3)));
		if (i < 40 * 20 || !some(3))
			check(&s, kind, draw_planes(&s, kind));
	}
	printf("%ld pictures with %ld levels of more than 7 bits. Samples are up to %.3f from the exact ones, and colors with half the size %.3f.\n",
		pictures, large_levels, samples[0].most, samples[1].most);
	printf("Strengths are up to half a step + %.4f from the level, and + %.4f from quality 90 on.\n", strengths[0].most, strengths[1].most);
	printf("%ld levels are left out, and %ld blocks have samples behind white or black. The others lose up to %.3f of what they may.\n", dropped_levels, pushed_blocks,
		most_lost);
	printf("%ld scans have one code for the means of brightness and colors, %ld one for the other levels, and %ld one from an earlier scan.\n",
		shared_means, shared_others, kept_codes);
	printf("%ld files have only brightness.\n", gray_files);
	if (count >= 1000 && (!shared_means || !shared_others || !kept_codes))
		fail("some ways to save codes don't occur");
	printf("%ld squares have sharper colors, whose brightness is up to %.4f from the exact one, and %ld the usual ones. %ld pixels of the first are in flat areas.\n",
		sharp_squares, lights.most, usual_squares, flat_pixels);
	printf("%ld of their samples should be behind white or black, in %ld squares of 8 x 8. %ld of these got there.\n", beyond_samples, beyond_blocks, beyond_kept);
	printf("%ld squares keep the usual colors because rounding could decide which mean is stronger. In %ld, nobody can say what the writer sees.\n", tied_squares, close_squares);
	if (count >= 1000 && (sharp_squares < count || usual_squares < count || large_squares < 1000 || !tied_squares || close_squares > sharp_squares / 100 || flat_pixels < count || beyond_kept < count))
		fail("some kinds of squares don't occur");
	if (samples[0].most > 0.52 || samples[1].most > 1.02)
		fail("the samples aren't exact enough");
	return finish();
}
