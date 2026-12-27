/* jpeg-writer.c: libjpeg reads the files. Then each level has to be the right
 * one for the exact transform of samples that stand for the pixels, as
 * proofs/Spec/Results.lean and Lossy.lean say. */
#include "../jpeg-writer.h"
#include "check.h"
#define JPEG_INTERNALS
#include <jpeglib.h>
#include <setjmp.h>

enum Kind { FLAT, SMOOTH, DRAWING, BLACK_AND_WHITE, NOISE, SPARSE, WAVES, RED, EDGES, GRAY, NEARLY_GRAY, FEW_COLORS, KINDS, EACH_WAVE };

/* The writer in other-cpu.c */
int other_jpeg_write(const JpegSettings *s, uint8_t *pixels, Output *out);
int other_jpeg_write_planes(const JpegSettings *s, const uint8_t *planes, Output *out);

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
	const int half = s->quality < 90, w = (s->width + 15) / 16 * 16, h = (s->height + 15) / 16 * 16;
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
		const int per = c && s->quality < 90 ? 2 : 1, w = (s->width + per - 1) / per, h = (s->height + per - 1) / per;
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

static Plane
make_plane(const JpegSettings *s, const Source *source, int component)
{
	const uint8_t *const pixels = source->data;
	const int w = s->width, h = s->height, halved = s->quality < 90, per = halved && component ? 2 : 1;
	Error *const e = &samples[per == 2];
	static const int WEIGHTS[3][3] = { { 3735, 19235, 9798 }, { 16384, -10855, -5529 }, { -2664, -13720, 16384 } };
	const int half = per == 2, across = (w + 8 * per - 1) / (8 * per) * 8, rows = (h + per - 1) / per, columns = (w + per - 1) / per;
	Plane p = { across, (rows + 7) / 8 * 8, NULL };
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
usual_steps(int quality, uint16_t steps[2][64])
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
		/* Colors have the full size from 90 on. */
		const int whole = quality >= 90, percent = jpeg_quality_scaling(quality);
		const double times = !whole ? (percent + 3) / 400. : i ? (percent + 1.4) / 200 : (0.9 * percent + 1.6) / 400;
		unsigned table[64];
		for (int k = 0; k < 64; k++)
			table[k] = (unsigned) floor(STEPS[i ? 1 + whole : 0][k] * times + 0.5 + 1e-9);
		/* None is far above that of the standard, which are libjpeg's own. */
		table[0] = smaller(table[0], 152);
		for (int k = 0; k < 64; k++)
			table[k] = smaller(table[k], (int) floor(standard_step(i, k, quality) + (i && quality >= 90 ? 1.5 : 5) * allowance(quality) + 1e-9));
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
	usual_steps(s->quality, steps);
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
void jpeg_behind(const uint8_t *samples, int quality, int8_t *behind);
static long pushed_blocks, dropped_levels;
static double most_lost;

/* The strengths for which the levels of this block stand. Returns whether samples went behind white or black. */
static int
wanted_strengths(const Plane *p, int left, int top, int bright, int quality, double *out)
{
	transform(p, left, top, out);
	uint8_t samples[64];
	int8_t behind[64];
	int edges = 0;
	for (int i = 0; i < 64; i++) {
		samples[i] = p->samples[(top + i / 8) * p->w + left + i % 8];
		edges += samples[i] == 0 || samples[i] == 255;
	}
	if (!bright || !edges)
		return 0;
	jpeg_behind(samples, quality, behind);
	int other[64], any = 0;
	for (int i = 0; i < 64; i++) {
		any |= behind[i];
		if (behind[i] && !(samples[i] == 255 ? behind[i] > 0 && behind[i] <= 15 : samples[i] == 0 && behind[i] < 0 && behind[i] >= -15))
			fail("a sample behind white or black");
		other[i] = samples[i] + behind[i];
	}
	pushed_blocks += any != 0;
	transform(&(Plane) { 8, 8, other }, 0, 0, out);
	return any != 0;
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
 * writer takes at most 15 of what is behind, so these values count, too. */
static int
is_right_behind(const Plane *p, int left, int top, const int16_t *levels, const uint16_t *steps, int quality)
{
	double exact[64], strengths[64];
	transform(p, left, top, exact);
	int samples[64];
	for (int part = 0; part <= 32; part++) {
		/* 32 times each value, because planes have whole numbers. The transform takes 128 away. */
		for (int i = 0; i < 64; i++) {
			double value = 128;
			for (int k = 0; k < 64; k++)
				if (levels[k])
					value += levels[k] * steps[k] * wave_at(k % 8, i % 8) * wave_at(k / 8, i / 8);
			const double behind = value - fmin(255, fmax(0, value)), taken = part > 16 ? fmax(-15, fmin(15, behind)) : behind;
			samples[i] = lround(32 * (value - taken * (part > 16 ? part - 16 : part) / 16 - 128)) + 128;
		}
		transform(&(Plane) { 8, 8, samples }, 0, 0, strengths);
		for (int k = 0; k < 64; k++)
			strengths[k] /= 32;
		if (fabs(strengths[0] - exact[0]) <= 8 * (allowance(quality) - 1.02) && lost_too_much(exact, strengths, 0, quality) <= 1)
			return 1;
	}
	return 0;
}

/* Without an array, the file doesn't have this component, which is as if it had no levels. */
static const char *
check_component(struct jpeg_decompress_struct *c, jvirt_barray_ptr array, int i, const Plane *p, const uint16_t *steps, int quality, Error *e)
{
	const jpeg_component_info *const info = &c->comp_info[i];
	if (array && memcmp(info->quant_table->quantval, steps, 64 * sizeof(*steps)))
		return "the steps";
	static JBLOCK nothing[8192 / 8];
	const int per = i && quality < 90 ? 16 : 8, across = (c->image_width + per - 1) / per, down = (c->image_height + per - 1) / per;
	if (array && (across != (int) info->width_in_blocks || down != (int) info->height_in_blocks))
		return "the number of blocks";
	for (int y = 0; y < down; y++) {
		const JBLOCKROW row = array ? c->mem->access_virt_barray((j_common_ptr) c, array, y, 1, FALSE)[0] : nothing;
		for (int x = 0; x < across; x++) {
			double exact[64];
			if (!wanted_strengths(p, 8 * x, 8 * y, !i, quality, exact)) {
				double strengths[64];
				for (int k = 0; k < 64; k++)
					strengths[k] = row[x][k] * steps[k];
				const double lost = lost_too_much(exact, strengths, !!i, quality);
				most_lost = fmax(most_lost, lost);
				if (lost > 1 || fabs(strengths[0] - exact[0]) > 8 * (allowance(quality) - 1.02))
					return "a square that lost too much";
			} else if (!is_right_behind(p, 8 * x, 8 * y, row[x], steps, quality))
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
		const int per = s->quality < 90 ? 2 : 1;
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
		usual_steps(s->quality, steps);
		for (int i = 0; i < 3 && !wrong; i++) {
			planes[i] = make_plane(s, source, i);
			wrong = check_component(&c, i < components ? arrays[i] : NULL, i, &planes[i], steps[i > 0], s->quality, &strengths[s->quality >= 90]);
		}
		jpeg_finish_decompress(&c);
	}
	for (int i = 0; i < 3; i++)
		free(planes[i].samples);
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

/* Pixels of two colors that are equally bright, and gray together. If they share their color, the file is that of a gray
 * picture, at each side and for each number of pixels behind the last whole square. */
static void
check_pairs(int w, int h, int down, int quality)
{
	/* Blue comes first. */
	static const uint8_t COLORS[3][3] = { { 12, 149, 131 }, { 244, 107, 125 }, { 128, 128, 128 } };
	const JpegSettings s = { .width = w, .height = h, .quality = quality, .progressive = 1 };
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

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 3000);
	static uint8_t profile[200000];
	for (size_t i = 0; i < sizeof(profile); i++)
		profile[i] = some(256);
	/* Hundreds of levels in a row that aren't new in scans of last bits */
	for (int quality = 95; quality <= 100; quality++)
		check(&(JpegSettings) { .width = 700, .height = 90, .quality = quality, .progressive = 1 }, BLACK_AND_WHITE, draw(700, 90, BLACK_AND_WHITE, 1));
	/* The strongest waves, with the largest numbers that the transform can have */
	for (int i = 0; i < 32; i++) {
		static const uint8_t QUALITIES[] = { 1, 50, 89, 90, 95, 98, 99, 100 };
		const JpegSettings s = { .width = 128, .height = 128, .quality = QUALITIES[i / 4], .progressive = i & 1 };
		check(&s, EACH_WAVE, i & 2 ? draw_planes(&s, EACH_WAVE) : draw(s.width, s.height, EACH_WAVE, 1));
	}
	for (int quality = 60; quality < 100; quality += 5)
		check(&(JpegSettings) { .width = 400, .height = 300, .quality = quality, .progressive = 1 }, RED, draw(400, 300, RED, 1));
	/* Samples can go so far behind white and black that a block gets another mean. */
	for (int quality = 1; quality <= 100; quality += quality < 10 ? 1 : 6)
		check(&(JpegSettings) { .width = 256, .height = 256, .quality = quality }, EDGES, draw(256, 256, EDGES, 1));
	for (int quality = 1; quality <= 100; quality++) {
		const JpegSettings s = { .width = 128, .height = 128, .quality = quality };
		check(&s, NOISE, draw_losing(&s));
	}
	/* The last sizes with a single scan, and the first ones with several */
	for (int i = 0; i < 8; i++) {
		static const int SIDES[][2] = { { 128, 128 }, { 113, 145 }, { 100, 100 }, { 73, 137 } };
		const JpegSettings s = { .width = SIDES[i & 3][0], .height = SIDES[i & 3][1], .quality = i & 2 ? 81 : 80, .progressive = 1 };
		check(&s, i & 4 ? NOISE : DRAWING, draw(s.width, s.height, i & 4 ? NOISE : DRAWING, 1));
	}
	/* Files with brightness only are shorter for all pictures without colors, also at the last size with a single scan. */
	for (int i = 0; i < 400; i++) {
		const int n = i % 100, is_large = i / 100 % 2;
		const JpegSettings s = { .width = is_large ? 137 + n : 1 + n, .height = is_large ? 131 - n / 3 : 1 + n * 7 % 90, .quality = 1 + i * 37 % 100, .progressive = 1 };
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
	/* More than 2^16 tokens of a kind */
	for (int progressive = 0; progressive < 2; progressive++)
		check(&(JpegSettings) { .width = 1200, .height = 700, .quality = 50, .progressive = progressive }, NOISE, draw(1200, 700, NOISE, 1));
	/* All sizes up to some MCUs, and random ones */
	for (int i = 0; i < count; i++) {
		const int shape = some(40), quality = some(4) ? 1 + some(100) : 86 + some(15);
		JpegSettings s = {
			.width = i < 40 * 20 ? 1 + i % 40 : 1 + some(shape < 2 ? 2500 : shape < 20 ? 300 : 60),
			.height = i < 40 * 20 ? 1 + i / 40 : 1 + some(shape == 2 ? 1500 : shape < 20 ? 100 : 60),
			.quality = quality, .progressive = some(3) > 0, .careful = some(2),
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
	if (samples[0].most > 0.52 || samples[1].most > 1.02)
		fail("the samples aren't exact enough");
	return finish();
}
