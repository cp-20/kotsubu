/* Decode pictures and animations of the AV1 encoder with libaom, and compare them with the
 * pixels that the encoder expects. */
#include <aom/aom_decoder.h>
#include <aom/aomdx.h>
#include "check.h"
/* Probabilities use all 16 bits without a sign. */
#include "../av1/encoder-symbols.h"
#include "no-overflow.h"

/* In wild pictures, blocks choose any mode and size. */
static int wild;
#define COST(usual) (wild ? (int) some(3000) - 1000 : (usual))
#define COST_OF_4 COST(20)
#define COST_OF_8 COST(32)
#define COST_OF_16 COST(40)
#define COST_OF_32 COST(48)
#define COST_OF_DIRECTION COST(20)
#define COST_OF_SAME COST(8)
#define MOST_APART 3
#define MOST_IN_VAIN (wild ? (int) some(8) : 8)
#define PART_BACK (wild ? 1 + (int) some(200) : 100)
#define LEAST_BACK (wild ? (int) some(20) : 2)
#define MOST_KEPT (wild ? some(200000) : 8u << 20)
#define PLACE(best) (wild && some(2) ? (int) some(8) : (best))
#define COST_OF_CHANGE COST(-48)
#define COST_OF_EXACT_CHANGE COST(24)
#define SHIFT(found) (wild && some(2) ? any_shift() : (found))
#define COST_OF_VECTOR COST(40)
#define JOINED_SAVES COST(60)
#define LEAST_GUIDED (wild ? 1 + (int) some(20) : 16)
#define MOST_EXACT (wild ? (int) some(5) : 2)
#define VECTOR(found, square, number) any_vector(found, square, number)
#define IS_FOUND(any) (wild || (any))
#define COST_OF_FACTORS COST(56)
#define COST_OF_SLANTED (wild ? (int) some(100) : 70)
#define COST_OF_SAME_MODE COST(24)
#define COST_OF_SMOOTH COST(20)
#define LEAST_FOR_PREDICTION COST(100)
#define MOST_SMALL (wild ? (int) some(5) : 2)
#define MOST_MISSES (wild ? some(50) : 24u)
#define SELDOM (wild ? 1 + some(8) : 4u)
#define SELDOM_IN_PHOTO (wild ? 1 + some(8) : 16u)
#define COST_OF_EXACT_DIRECTION COST(16)
#define COST_OF_EXACT_OTHER 28
#define COST_OF_PALETTE COST(40)
#define COST_OF_FOUR COST(48)
#define SURE (wild ? (int) some(2000) : 80)
#define PRICE_OF_NAME(price) (wild ? (int) some(500) : (price))
#define LESS_FOR_LINES (wild ? (int) some(100) : 30)
#define COLORS_OF_DRAWN (wild ? 1 + (int) some(200) : 50)
#define LARGE_IN_DRAWN (wild ? (int) some(100) : 25)
#define MOST_OF_LARGEST (wild ? (int) some(300) : 143)
#define SURELY_ONE(log) (wild ? (int) some(150) : (log) == 4 ? 80 : 110)
#define SURELY_FOUR(log, drawn) (wild ? (int) some(400) : (log) == 4 ? 140 - 10 * (drawn) : 200 - 50 * (drawn))
#define SURELY_FLAT (wild ? (int) some(200) : 100)
#define PROMISING (wild ? (int) some(200) : 105)
#define LEAST_FOR_FOURTHS (wild ? (int) some(1000) : 200)
#define CLOSE_PART (wild ? (int) some(50) : 5)
#define CLOSE_BITS (wild ? (int) some(100) : 30)
#define COST_OF_COLOR 40
#define COST_OF_LIKELY 2
#define COST_OF_OTHER 44
/* They also have any of the weights in encoder-tables.h, and any quantizers. */
#define WEIGHTS_OF_LUMA(index, animated, drawn) (wild ? 3 + 2 * (int) some(4) : (drawn) || ((animated) && (index) < 20) ? 9 : (index) < 72 ? 7 : 3)
#define WEIGHTS_OF_COLORS(halved, drawn) (wild ? 1 + 2 * (int) some(2) : (drawn) ? 3 : 1)
#define FIRST_COLORS(halved) (wild ? (int) some(127) - 63 : 0)
#define OTHER_COLORS(halved, drawn) (wild ? (int) some(127) - 63 : (halved) ? -20 : (drawn) ? 0 : 30)
#define LEAST_DRAWN (wild ? (int) some(101) : 56)
#define LEAST_BETWEEN(planes) (wild ? (int) some(101) : (planes) ? 40 : 25)
#define STEPS_BY_CONTRAST(drawn) (wild ? some(5) / 1.0f : (drawn) ? 0.5f : 1.0f)
#define CALM 7.0f
static int filtered;
#define FILTERED filtered
#define LEAST_CONTRAST 64.0f
/* A search for the smallest files can try anything, see any_search(). */
#define SEARCH_SETTING static

#include "../av1/encoder-moves.h"
static Shift
any_shift(void)
{
	const int distance = some(3) ? (int) some(8 * MOST_SHIFT + 1) - 4 * MOST_SHIFT : 4 * ((int) some(SHIFTS) - MOST_SHIFT);
	return some(2) ? (Shift) { distance, 0 } : (Shift) { 0, distance };
}

#include "../av1/encoder-later.h"
static Vector any_vector(Vector found, const void *square, int number);

struct Av1;
static void keep(const struct Av1 *a);
#define AFTER_SUPERBLOCK(a) keep(a)
/* What is in variables without a value: this one, unless it's negative */
static int unknown = -1;
#define UNKNOWN(x) memset(&(x), unknown, unknown < 0 ? 0 : sizeof(x))
#include "../av1/encoder.c"

/* What the search tries for a wild picture: shapes of blocks, predictions and kinds of transforms that it hardly ever chooses otherwise */
static void
any_search(void)
{
	static Care usual[2];
	Care *const cares[2] = { &care_of_photos, &care_of_drawings };
	for (int i = 0; i < 2; i++) {
		if (!usual[i].ways)
			usual[i] = *cares[i];
		*cares[i] = usual[i];
		if (!wild)
			continue;
		Care c = { .ways = 1 + some(4), .colors = 1 + some(3), .color_modes = some(5), .kinds = 1 + some(4), .near = some(200), .near_kinds = some(200), .by_slope = some(4),
			.by_slope4 = some(3), .modes4 = 3 + some(5), .looks = 1 + some(8), .color_looks = 1 + some(5), .patience = some(150), .trust = 1 + some(200), .whole = some(5),
			.busy = some(100), .paints = some(4), .color_paints = some(2), .price_of_places = some(120), .flat = 1 + some(200), .more_for_flat = some(100), .thirds = some(2) ? 1000 : some(200) };
		for (int k = 0; k < 3; k++) {
			c.enough[k] = some(3) ? 0 : some(4000);
			c.halves[k] = some(3) ? 0 : some(200);
			c.stripes[k] = some(3) ? 0 : some(200);
			c.quarters[k] = some(5);
		}
		/* Only drawn pictures have palettes. */
		if (!i)
			c.paints = c.color_paints = 0;
		*cares[i] = c;
	}
}

/* In wild pictures, squares of 8, 16, 32 or 64 pixels of a superblock have any vector that is possible: with parts of a pixel or without
 * them, often as far as it goes, up to the edges of the picture, or one that another square had. The first call for a superblock has
 * the number 0. */
static Vector
any_vector(Vector found, const void *square, int number)
{
	static Vector chosen[64], last[4];
	static int way, log;
	if (!number) {
		way = wild ? some(3) : 0;
		log = some(4);
	}
	const int first = (number & 56 & -(8 << log)) | (number & 7 & -(1 << log));
	if (first == number) {
		const int unit = some(3) ? PIXEL : QUARTER, most = some(3) ? PIXEL * (int) some(MOST_VECTOR + 1) : PIXEL * MOST_VECTOR, count = most / unit;
		const Vector new = { unit * ((int) some(2 * count + 1) - count), some(8) ? unit * ((int) some(2 * count + 1) - count) : most * (some(2) ? 1 : -1) };
		chosen[number] = !some(6) ? (Vector) { 0, 0 } : some(3) ? new : last[some(4)];
		last[some(4)] = chosen[number];
	}
	return way && is_possible_vector(square, chosen[first]) ? chosen[first] : found;
}

enum { ROW = AV1_SIDE, ROWS = 512 };
static uint8_t kept_pixels[PLANES][ROW * ROWS];

/* The pixels around a superblock have to be those of this picture. It can predict from them, also from those above the next one.
 * Behind the picture, a superblock that stays repeats the edge, and the last picture can have others there. */
static void
check_around(const Av1 *a, int plane)
{
	const int halved = plane ? a->scene.halved : 0, side = SIDE >> halved, x = a->x >> halved, y = a->y >> halved;
	const int tile = at_most(a->first + tile_side(a->width), a->settings.width), end = at_most(x + 2 * side, (tile + halved) >> halved), rows = at_most(side, ((a->settings.height + halved) >> halved) - y);
	const uint8_t *const kept = kept_pixels[plane] + y * ROW + x, *const lines = a->lines + plane * a->width;
	int wrong = 0;
	if (a->y)
		wrong |= memcmp(lines + x, kept - ROW, end - x) ? 1 : 0;
	if (a->y && a->x > a->first)
		wrong |= a->corner[plane] != kept[-ROW - 1] ? 2 : 0;
	for (int i = 0; i < rows && a->x > a->first; i++)
		wrong |= a->scene.pixels[plane][CORNER + i * PITCH - 1] != kept[i * ROW - 1] ? 4 : 0;
	if (wrong)
		fail("%d x %d, picture %d: the pixels around the superblock at %d, %d in plane %d are old: %s%s%s", a->settings.width, a->settings.height, a->number, a->x, a->y, plane,
			wrong & 1 ? "above " : "", wrong & 2 ? "corner " : "", wrong & 4 ? "left" : "");
}

static void
keep(const Av1 *a)
{
	/* If all of it stays, it's only made of copies. */
	for (int k = 0; k < a->planes && !(a->number && !~a->later->same); k++)
		check_around(a, k);
	/* Those of the last frame are still there. */
	for (int k = 0; k < a->planes && !is_kept(a); k++) {
		const int halved = k ? a->scene.halved : 0;
		for (int y = 0; y < a->bottom >> halved; y++)
			memcpy(kept_pixels[k] + ((a->y >> halved) + y) * ROW + (a->x >> halved), a->scene.pixels[k] + CORNER + y * PITCH, a->right >> halved);
	}
}

/* Pixels of a kind: 0 noise, 1 waves, 2 flat with lines, 3 one color, 4 the
 * largest waves, 5 noise that gets stronger from left to right, 6 few colors,
 * 7 areas where rows or columns are the same, 8 fine patterns of two colors. The next ones are certain patterns in black
 * and white. */
enum { KINDS = 9, PATTERNS = 3 * 4 * 4 };
static void
paint_drawing(uint8_t *rgba, int width, int height, int kind)
{
	uint8_t colors[12][4];
	const int count = 1 + some(12), change = 1 + some(12), side = 1 + some(100), other = 1 + some(100);
	for (int i = 0; i < 12; i++) {
		for (int k = 0; k < 4; k++)
			colors[i][k] = some(3) ? some(256) : i && some(2) ? colors[some(i)][k] : some(2) * 255;
	}
	uint32_t *const to = (uint32_t *) rgba;
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			uint32_t *const p = to + y * width + x;
			const int area = (y / side * 7 + x / other) % 5, from_above = kind == 7 ? area < 2 && y % side : some(2), first = kind == 7 && !(y % side && x % other);
			if (y && from_above && (kind == 7 || some(change)))
				*p = p[-width];
			else if (x && !first && (kind == 7 ? area < 4 : some(change)))
				*p = p[-1];
			else
				memcpy(p, colors[some(count)], 4);
		}
	}
}

/* Columns, rows or a checkerboard, with sides of 1, 2, 4 or 8 pixels. Nothing costs more than a change between two strong
 * colors there. */
static void
paint_pattern(uint8_t *rgba, int width, int height, int number, int strength)
{
	const int way = number % 3, across = number / 3 % 4, down = number / 12;
	uint8_t colors[2][4] = { { 0, 0, 0, 0 }, { 255, 255, 255, 255 } };
	for (int k = 0; k < 4 && strength < 2; k++) {
		colors[0][k] = strength ? 255 * some(2) : some(256);
		colors[1][k] = strength ? 255 - colors[0][k] : some(256);
	}
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const int column = x >> across & 1, row = y >> down & 1;
			memcpy(rgba + 4 * (y * width + x), colors[way == 0 ? column : way == 1 ? row : column ^ row], 4);
		}
	}
}

static void
paint(uint8_t *rgba, int width, int height, int kind)
{
	if (kind >= 8) {
		paint_pattern(rgba, width, height, kind > 8 ? kind - KINDS : some(PATTERNS), kind > 8 ? 2 : !!some(4));
		return;
	}
	if (kind > 5) {
		paint_drawing(rgba, width, height, kind);
		return;
	}
	const int parts[8] = { some(256), some(256), some(256), some(256), some(256), some(256), some(256), some(256) };
	/* Noise of only black and white has the largest waves that no palette takes. */
	const int hard = kind == 0 && !some(3);
	const int period = 1 + some(40), slope = some(64), size = 4 << some(4), u = some(size), v = some(size), inner = 1 + some(size);
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const int one = hard ? 255 * some(2) : 0;
			for (int k = 0; k < 4; k++) {
				const double wave = sin((x * (slope - 32) + y * (32 - k) + parts[k]) / (32.0 * period));
				const double largest = cos((2 * (x % size) + 1) * u * M_PI / (2 * size)) * cos((2 * (y % size) + 1) * v * M_PI / (2 * size));
				rgba[4 * (y * width + x) + k] = hard ? one : kind == 0 ? some(256) : kind == 1 ? 128 + 120 * wave + some(8) :
					kind == 2 ? parts[(x / period + y / (slope + 1)) % 2 * 4 + k] : kind == 3 ? parts[k] :
					kind == 4 ? (largest > 0 && (x % size < inner || k & 1) ? 255 : 0) : 128 + ((int) some(256) - 128) * x / width;
			}
		}
	}
}

/* The next picture of an animation: some areas move, change completely or become their opposite, others change a little, and most
 * stay. Sometimes, it's the opposite of the last one everywhere, or only a small area changes. */
static void
change(uint8_t *rgba, const uint8_t *before, int width, int height, int kind)
{
	memcpy(rgba, before, (size_t) 4 * width * height);
	uint8_t *const other = malloc((size_t) 4 * width * height);
	const int turn = kind >= KINDS || !some(5), small = !turn && !some(3), most_w = small ? at_most(width, 70) : width, most_h = small ? at_most(height, 70) : height;
	for (int i = 0; turn && i < 4 * width * height; i++)
		rgba[i] = 255 - rgba[i];
	/* A part or all of it moves. New pixels come from the other side. */
	if (!turn && !small && some(2)) {
		const Shift quarters = any_shift(), shift = { quarters.x / 4, quarters.y / 4 };
		const int left = some(3) ? 0 : some(width), top = some(3) ? 0 : some(height);
		for (int y = top; y < height; y++)
			for (int x = left; x < width; x++)
				memcpy(rgba + 4 * (y * width + x), before + 4 * ((y + shift.y + 64 * height) % height * width + (x + shift.x + 64 * width) % width), 4);
	}
	for (int i = turn ? 0 : small ? 1 : some(4); i > 0; i--) {
		const int w = 1 + some(most_w), h = 1 + some(most_h), left = some(width - w + 1), top = some(height - h + 1), way = some(3), noise = 1 + some(40);
		paint(other, width, height, some(KINDS));
		for (int y = top; y < top + h; y++) {
			for (int x = 4 * left; x < 4 * (left + w); x++) {
				uint8_t *const to = rgba + 4 * y * width + x;
				const int value = *to + (int) some(noise) - noise / 2;
				*to = way == 0 ? other[4 * y * width + x] : way == 1 ? 255 - *to : value < 0 ? 0 : value > 255 ? 255 : value;
			}
		}
	}
	free(other);
}

/* A part of another picture replaces that of this one, or all of it. */
static void
bring_back(uint8_t *rgba, const uint8_t *from, int width, int height)
{
	const int all = !some(6), w = all ? width : 1 + some(width), h = all ? height : 1 + some(height), left = some(width - w + 1), top = some(height - h + 1);
	for (int y = top; y < top + h; y++)
		memcpy(rgba + 4 * (y * width + left), from + 4 * (y * width + left), 4 * w);
}

/* Compare what libaom shows with the pixels that the encoder expects, and with the source. Returns 0 if they are different. */
static int
same_picture(const char *name, const Av1 *a, const aom_image_t *image, const uint8_t *rgba)
{
	const int width = a->settings.width, height = a->settings.height, alpha = a->settings.alpha;
	for (int plane = 0; plane < a->planes; plane++) {
		double errors = 0;
		int seen = 0;
		const int half = plane ? a->scene.halved : 0;
		for (int y = 0; y < (height + half) >> half; y++) {
			for (int x = 0; x < (width + half) >> half; x++) {
				const int is = image->planes[plane][y * image->stride[plane] + x], expected = kept_pixels[plane][y * ROW + x];
				/* The mean of all pixels to which this sample belongs */
				double p[4] = { 0 };
				int faint = 0;
				for (int i = 0; i < 1 + 3 * half; i++) {
					const uint8_t *const one = rgba + 4 * (at_most((y << half) + (i >> 1), height - 1) * width + at_most((x << half) + (i & 1), width - 1));
					faint |= one[3] < FAINT && !alpha && !a->lossless;
					for (int k = 0; k < 4; k++)
						p[k] += one[k] / (1.0 + 3 * half);
				}
				const double luma = 0.299 * p[0] + 0.587 * p[1] + 0.114 * p[2];
				const double error = is - (alpha ? p[3] : plane == 0 ? luma : plane == 1 ? 128 + (p[2] - luma) / 1.772 : 128 + (p[0] - luma) / 1.402);
				/* The colors of pixels that are hardly seen can be others. */
				if (!faint) {
					errors += error * error;
					seen++;
				}
				if (is != expected || (a->lossless && is != p[alpha ? 3 : plane == 0 ? 1 : plane == 1 ? 2 : 0])) {
					fail("%s: plane %d is %d instead of %d at %d, %d", name, plane, is, expected, x, y);
					return 0;
				}
			}
		}
		/* The superblocks with the most contrast have the largest steps, and the weights multiply those of fast waves. */
		const double step = step_of(ac_steps, in_range(a->quantizer + MOST_MORE * STEP_OF_INDEX + (plane ? 30 : 0))) / 8.0, mean = errors / (seen + !seen);
		/* The search takes smaller levels if the waves don't fit 16 bits otherwise, which only happens with patterns. */
		if (!a->lossless && !wild && seen >= 256 >> 2 * half && mean > step * step * (a->search ? 1.5 : 1) + 2)
			fail("%s: the mean squared error of plane %d is %.1f, with steps of %.1f", name, plane, mean, step);
	}
	return 1;
}

/* A file only depends on the picture and the settings, and not on what was in the memory before. */
static void
check_again(void)
{
	const int width = 16 + some(120), height = 16 + some(120), kind = some(KINDS);
	const Av1Settings settings = { .width = width, .height = height, .quality = 10 + some(90), .halved = some(3) > 0, .alpha = !some(8), .effort = some(3) ? EFFORT_SMALL : some(2), .searched = some(3) > 0 };
	uint8_t *const rgba = malloc((size_t) 4 * width * height);
	paint(rgba, width, height, kind);
	/* Without colors, 128 is what these planes have, so nothing hides that an unknown value counts. */
	for (int i = 0, gray = some(2); i < 4 * width * height && gray; i += 4)
		rgba[i] = rgba[i + 2] = rgba[i + 1];
	Output files[2] = { 0 };
	for (int i = 0; i < 2; i++) {
		Av1 *const a = av1_new(&settings);
		unknown = i ? 255 : 128;
		if (!av1_picture(a, &(Av1Picture) { .rgba = rgba, .stride = 4 * width, .bottom = height }, &files[i]))
			fail("no memory for a picture");
		unknown = -1;
		av1_free(a);
	}
	free(rgba);
	const Piece *p = files[0].first, *q = files[1].first;
	for (; p && q && p->size == q->size && !memcmp(p->data, q->data, p->size); p = p->next)
		q = q->next;
	if (p || q)
		fail("%d x %d, quality %d, halved %d, effort %d, kind %d: another file if the memory had something else before", width, height, settings.quality, settings.halved, settings.effort, kind);
	output_clear(&files[0]);
	output_clear(&files[1]);
}

/* Give so many pixels at all edges one color: white, black or another one. */
static void
paint_margin(uint8_t *rgba, int width, int height, int margin, uint8_t color[3])
{
	const int gray = some(3);
	for (int k = 0; k < 3; k++)
		color[k] = gray < 2 ? 255 * gray : (int) some(256);
	for (int y = 0; y < height; y++)
		for (int x = 0; x < width; x++)
			if (x < margin || y < margin || x >= width - margin || y >= height - margin) {
				memcpy(rgba + 4 * (y * width + x), color, 3);
				rgba[4 * (y * width + x) + 3] = 255;
			}
}

static void
check(aom_codec_ctx_t *decoder, int width, int height, int quality, int halved, int alpha, int kind, int frames, int returns)
{
	uint8_t *rgba = malloc((size_t) 4 * width * height), *before = malloc((size_t) 4 * width * height);
	paint(rgba, width, height, kind);
	/* Blocks at an edge with one color are coded in other ways, also if the margin is narrower than they are. */
	if (frames == 1 && !some(4))
		paint_margin(rgba, width, height, 1 + some(12), (uint8_t[3]) { 0 });
	/* Everything can come back again and again: each part of a frame is from one of these pictures. */
	enum { STATES = 3 };
	uint8_t *const states = malloc((size_t) 4 * width * height * STATES);
	for (int i = 0; i < STATES && returns; i++)
		paint(states + (size_t) 4 * width * height * i, width, height, some(KINDS));
	/* The smallest animations use the most ways, and patterns need the widest numbers in the search for still pictures. */
	const enum Effort effort = (frames > 1 && some(2)) || kind >= KINDS ? EFFORT_SMALL : some(3);
	any_search();
	Av1 *const a = av1_new(&(Av1Settings) { .width = width, .height = height, .quality = quality, .halved = halved, .alpha = alpha, .effort = effort, .searched = some(4) > 0, .animated = frames > 1 });
	/* The encoder doesn't know the pixels after the filters. */
	filtered = frames == 1 && !a->lossless && some(8) == 0;
	for (int i = 0, right = 1; i < frames && right; i++) {
		char name[120];
		snprintf(name, sizeof(name), "%d x %d, quality %d, halved %d, alpha %d, effort %d, kind %d, wild %d, picture %d of %d", width, height, quality, halved, alpha, effort, kind, wild, i, frames);
		const int stays = i && !some(6);
		if (i) {
			uint8_t *const last = rgba;
			rgba = before;
			before = last;
			if (stays)
				memcpy(rgba, before, (size_t) 4 * width * height);
			else if (!returns || !some(8))
				change(rgba, before, width, height, kind);
			else {
				memcpy(rgba, before, (size_t) 4 * width * height);
				for (int j = 1 + some(3); j > 0; j--)
					bring_back(rgba, states + (size_t) 4 * width * height * some(STATES), width, height);
			}
		}
		Output out = { 0 };
		const int complete = av1_picture(a, &(Av1Picture) { .rgba = rgba, .stride = 4 * width, .before = i ? before : NULL, .bottom = height }, &out);
		uint8_t *const data = malloc(out.size);
		size_t size = 0;
		for (const Piece *p = out.first; p; size += p->size, p = p->next)
			memcpy(data + size, p->data, p->size);
		/* Only the key frame can't be shown again. */
		if (stays && i > 1 && size != 3)
			fail("%s: nothing changed, but it has %zu bytes", name, size);
		aom_codec_iter_t next = NULL;
		const aom_image_t *image = NULL;
		if (!complete || size != out.size || aom_codec_decode(decoder, data, size, NULL)) {
			fail("%s: %zu bytes, %s, %s", name, size, aom_codec_error(decoder), aom_codec_error_detail(decoder) ? aom_codec_error_detail(decoder) : "");
			right = 0;
		}
		else if (!(image = aom_codec_get_frame(decoder, &next)) || (int) image->d_w != width || (int) image->d_h != height || image->monochrome != alpha ||
			(!alpha && image->fmt != (a->scene.halved ? AOM_IMG_FMT_I420 : AOM_IMG_FMT_I444))) {
			fail("%s: no picture", name);
			right = 0;
		}
		else if (!filtered)
			right = same_picture(name, a, image, rgba);
		output_clear(&out);
		free(data);
	}
	av1_free(a);
	free(rgba);
	free(before);
	free(states);
}

/* A picture with one color all around, such as a product on white, stays on a page of this color. It's seen as a box if its edge has another one. So white and
 * black have to stay exactly that, and other colors about the same: these can be between two steps of the quantizer, which are large with a low quality. Then
 * the filters of a decoder can change a few pixels by 1 or 2, or by more if the last block at the right or below has only some pixels in the picture, and the
 * one before it isn't completely in the margin. */
static void
check_frame(aom_codec_ctx_t *decoder)
{
	const int unit = some(2) ? 8 : 1, width = (24 + some(200)) & -unit, height = (24 + some(200)) & -unit, margin = 8 + some(20), quality = 20 + some(80), halved = some(2), kind = some(KINDS);
	uint8_t *const rgba = malloc((size_t) 4 * width * height), color[3];
	paint(rgba, width, height, kind);
	for (int i = 0; i < width * height; i++)
		rgba[4 * i + 3] = 255;
	paint_margin(rgba, width, height, margin, color);
	const int strict = (!color[0] || color[0] == 255) && color[1] == color[0] && color[2] == color[0];
	wild = 0, filtered = 1;
	any_search();
	const enum Effort effort = some(3);
	Av1 *const a = av1_new(&(Av1Settings) { .width = width, .height = height, .quality = quality, .halved = halved, .effort = effort, .searched = some(4) > 0 });
	Output out = { 0 };
	av1_picture(a, &(Av1Picture) { .rgba = rgba, .stride = 4 * width, .bottom = height }, &out);
	uint8_t *const data = malloc(out.size);
	size_t size = 0;
	for (const Piece *p = out.first; p; size += p->size, p = p->next)
		memcpy(data + size, p->data, p->size);
	aom_codec_iter_t next = NULL;
	const aom_image_t *const image = aom_codec_decode(decoder, data, size, NULL) ? NULL : aom_codec_get_frame(decoder, &next);
	const double luma = 0.299 * color[0] + 0.587 * color[1] + 0.114 * color[2], colors[3] = { luma, 128 + (color[2] - luma) / 1.772, 128 + (color[0] - luma) / 1.402 };
	double own = 0, shown = image ? 0 : 255;
	for (int plane = 0; plane < PLANES && image; plane++) {
		const int w = plane ? (width + halved) >> halved : width, h = plane ? (height + halved) >> halved : height;
		for (int y = 0; y < h; y++)
			for (int x = 0; x < w; x += y && y < h - 1 && w > 1 ? w - 1 : 1) {
				own = fmax(own, fabs(kept_pixels[plane][y * ROW + x] - colors[plane]));
				shown = fmax(shown, fabs(image->planes[plane][y * image->stride[plane] + x] - colors[plane]));
			}
	}
	const int rest = width % 8 > height % 8 ? width % 8 : height % 8, wide = margin >= 8 + rest, most = wide ? strict ? 0 : quality < 40 ? 9 : 6 : 12;
	if (own > most || shown > (most ? most : 2))
		fail("%d x %d, quality %d, halved %d, effort %d, searched %d, kind %d, margin %d: the edge with %d, %d, %d is off by %.1f, and %.1f after the filters", width, height, quality, halved,
			effort, a->settings.searched, kind, margin, color[0], color[1], color[2], own, shown);
	output_clear(&out);
	av1_free(a);
	free(data);
	free(rgba);
}

/* The inverse transforms have to be exactly those of the specification for all
 * waves that they are used for. */
static void
check_transforms(void)
{
	const int log = 2 + some(4), side = log < 4 ? 1 << log : 16, count = side * side;
	const int part = some(3) ? side : side / 2, largest = 1 << (3 + some(13)), many = 1 + some(8), colors = some(2);
	static int16_t waves[256] __attribute__((aligned(16)));
	Quantizer q;
	prepare_quantizer(&q, some(256), 1 + some(255), colors ? 1 + 2 * some(2) : 3 + 2 * some(4), colors, log);
	memset(waves, 0, sizeof(waves));
	for (int u = 0; u < part; u++) {
		for (int v = 0; v < part; v++) {
			if (!some(many))
				waves[u * side + v] = (int) some(2 * largest) - largest;
		}
	}
	vec sums[2] = { wasm_i16x8_const_splat(0), wasm_i16x8_const_splat(0) };
	for (int i = 0; i < count / 8; i++) {
		const vec size = wasm_i16x8_abs(wasm_v128_load(waves + 8 * i));
		vec *const sum = &sums[side == 16 ? i & 1 : side == 4 ? i : 0];
		*sum = wasm_u16x8_add_sat(*sum, size);
	}
	/* The limits are for waves before their quantization. */
	q.column = wasm_i16x8_splat(log == 2 ? 32767 : 23170);
	q.all = (log == 2 ? 32767 : 23170) << (log < 4 ? log - 2 : 2);
	const int usual = fits(&q, sums[0], sums[1]);
	uint8_t is[32 * PITCH], expected[32 * PITCH];
	for (unsigned i = 0; i < sizeof(is); i++)
		is[i] = expected[i] = some(256);
	const int exact = careful_inverse(waves, log, expected, PITCH);
	if (!usual)
		return;
	const vec *const in = (const vec *) waves;
	/* With an early end, only a quarter of the waves is used. */
	inverse(in, is, log, part == side ? count : 2);
	if (!exact || memcmp(is, expected, sizeof(is)))
		fail("inverse transform of %d waves up to %d: %s", part, largest, exact ? "other pixels" : "needs more than 16 bits");

	memset(waves, 0, sizeof(waves));
	waves[0] = (int) some(65535) - 32767;
	memcpy(expected, is, sizeof(is));
	if (!careful_inverse(waves, log, expected, PITCH))
		return;
	inverse_flat(waves[0], is, log);
	if (memcmp(is, expected, sizeof(is)))
		fail("flat inverse transform of %d for a side of %d", waves[0], 1 << log);
}

/* Pixels have to come back from their waves nearly the same. */
static void
check_forward(void)
{
	const int log = 2 + some(4), n = 1 << log, side = n < 16 ? n : 16, noise = 1 + some(256), slope = some(9), wide = 1 + some(3);
	uint8_t pixels[32 * PITCH] __attribute__((aligned(16))), back[32 * PITCH] = { 0 };
	for (int y = 0; y < 32; y++) {
		for (int x = 0; x < PITCH; x++)
			/* Only slow waves are kept in the largest blocks. */
			pixels[y * PITCH + x] = log < 5 ? some(noise) : 128 + 100 * cos(x * slope / 40.0) * cos(y * wide / 20.0);
	}
	vec waves[32];
	if (log == 2) {
		vec both[4];
		const int second = some(2);
		forward4(pixels, both);
		waves[0] = both[2 * second], waves[1] = both[2 * second + 1];
		for (int y = 0; y < 4; y++)
			memmove(pixels + y * PITCH, pixels + y * PITCH + 4 * second, 4);
	}
	else
		forward(pixels, waves, log);
	if (!careful_inverse((const int16_t *) waves, log, back, PITCH))
		fail("waves from a block with a side of %d are too large", n);
	int worst = 0;
	for (int y = 0; y < n; y++) {
		for (int x = 0; x < n; x++) {
			const int error = abs(back[y * PITCH + x] - pixels[y * PITCH + x]);
			worst = error > worst ? error : worst;
		}
	}
	if (worst > (log < 5 ? 2 : 4))
		fail("a pixel changes by %d in a block with a side of %d (%d waves down)", worst, n, side);
}

/* The search has to find how far noise moved. */
static void
check_search(void)
{
	const int width = 100 + some(300), height = 100 + some(300), across = some(2), room = at_most(((across ? width : height) - 17) / 2, MOST_SHIFT);
	const int distance = (int) some(2 * room + 1) - room, alpha = some(2), whole = some(2);
	uint8_t *const before = malloc((size_t) 4 * width * height), *const now = malloc((size_t) 4 * width * height);
	for (int i = 0; i < 4 * width * height; i++)
		before[i] = some(256);
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const int from_x = (x + across * distance + width) % width, from_y = (y + !across * distance + height) % height;
			memcpy(now + 4 * (y * width + x), before + 4 * (from_y * width + from_x), 4);
		}
	}
	const Shift found = find_shift(now, before, 4 * width, width, height, (Area) { 0, 0, width, height }, alpha ? 0xff000000 : 0xffffff, whole);
	/* What leaves on one side comes back on the other one, so the way round is right, too. A quarter of a pixel next to it makes the noise
	 * weaker, so that can be closer where nothing is right. */
	const int around = 4 * (across ? width : height), off = abs((across ? found.x : found.y) - 4 * distance) % around;
	if ((off > !whole && off < around - !whole) || (across ? found.y : found.x))
		fail("%d x %d pixels moved by %d, across %d, alpha %d, but the search says %d, %d quarters", width, height, distance, across, alpha, found.x, found.y);
	free(before);
	free(now);
}

/* and how far lines moved by quarters of a pixel, up to one of them. If that's less than a pixel, the lines next to them can be as good. */
static void
check_quarters(void)
{
	enum { MOST = 400 };
	/* The search compares 16 lines at a time, and those that come from outside don't count. */
	const int width = 160 + some(MOST - 160), height = 160 + some(MOST - 160), across = some(2), size = 4 + some(4 * 23), distance = some(2) ? size : -size;
	/* A line in quarters, which only has slow waves */
	uint8_t line[4 * MOST + 8 * 24 + 16];
	uint32_t noise = some(256);
	for (unsigned i = 0; i < sizeof(line); i++) {
		if (i % 8 == 0)
			noise = some(256);
		line[i] = i ? (3 * line[i - 1] + noise + 2) / 4 : noise;
	}
	uint8_t *const before = malloc((size_t) 4 * width * height), *const now = malloc((size_t) 4 * width * height);
	for (int y = 0; y < height; y++) {
		for (int x = 0; x < width; x++) {
			const int at = 4 * 24 + 4 * (across ? x : y);
			memset(before + 4 * (y * width + x), line[at], 4);
			memset(now + 4 * (y * width + x), line[at + distance], 4);
		}
	}
	const Shift found = find_shift(now, before, 4 * width, width, height, (Area) { 0, 0, width, height }, 0xffffff, 0);
	if (abs((across ? found.x : found.y) - distance) > 1 || (across ? found.y : found.x))
		fail("%d x %d pixels moved by %d quarters, across %d, but the search says %d, %d", width, height, distance, across, found.x, found.y);
	free(before);
	free(now);
}

/* The planes of colors, against exact numbers */
static void
check_colors(void)
{
	static uint8_t planes[PLANES][PLANE_BYTES];
	const int width = 1 + some(SIDE), height = 1 + some(SIDE);
	uint8_t rgba[SIDE * SIDE * 4];
	for (int i = 0; i < 4 * width * height; i++)
		rgba[i] = some(4) ? some(256) : some(2) * 255;
	uint8_t *const exact = malloc(4 * width * height);
	memcpy(exact, rgba, 4 * width * height);
	load_colors(planes, exact, 4 * width, width, height);
	free(exact);
	for (int y = 0; y < ((height + 7) & ~7); y++) {
		for (int x = 0; x < ((width + 7) & ~7); x++) {
			const uint8_t *const p = rgba + 4 * (at_most(y, height - 1) * width + at_most(x, width - 1));
			const double luma = 0.299 * p[0] + 0.587 * p[1] + 0.114 * p[2];
			const double expected[PLANES] = { luma, 128 + (p[2] - luma) / 1.772, 128 + (p[0] - luma) / 1.402 };
			for (int k = 0; k < PLANES; k++) {
				const int is = planes[k][CORNER + y * PITCH + x];
				if (fabs(is - fmin(expected[k], 255)) > 0.52) {
					fail("plane %d is %d instead of %.2f for %d, %d, %d", k, is, expected[k], p[0], p[1], p[2]);
					return;
				}
			}
		}
	}
}

/* What symbols cost, against the logarithm with straight lines between the powers of two */
static void
check_prices(void)
{
	/* A table has a zero after its last symbol, also with the most symbols. */
	enum { TABLES = 20, APART = 32 };
	_Alignas(16) uint16_t tables[APART * TABLES] = { 0 };
	int symbols[TABLES];
	for (int k = 0; k < TABLES; k++) {
		uint16_t *const t = tables + APART * k;
		symbols[k] = 2 + some(15);
		for (int i = 1, left = 32768; i < symbols[k]; i++)
			t[i] = left = some(left + 1);
		t[0] = some(33);
	}
	/* Nothing after the three words that it can read */
	const int count = some(40);
	uint32_t *const words = malloc((count + 3) * sizeof *words);
	double expected = 0;
	for (int i = 0; i < count + 3; i++) {
		const int k = some(TABLES), symbol = some(symbols[k]), last = symbol == symbols[k] - 1;
		int log;
		words[i] = WORD(APART / 8 * k, symbols[k]) + symbol * NEXT_SYMBOL;
		const double part = frexp((symbol ? tables[APART * k + symbol] : 32768) - (last ? 0 : tables[APART * k + symbol + 1]) + 1, &log);
		expected += i < count ? 15 - (log - 2 + 2 * part) : 0;
	}
	const int is = price_of_words(tables, words, words + count);
	if (is != floor(8 * expected))
		fail("%d symbols cost %d instead of %.3f eighths of a bit", count, is, 8 * expected);
	free(words);
}

/* A pixel in quarters of the way to the next one: the middle is rounded up, and so is what is between that and the closer one. */
static int
pixel_between(int a, int b, int quarters)
{
	const int mean = (a + b + 1) >> 1;
	return !quarters ? a : quarters == 2 ? mean : (mean + (quarters == 1 ? a : b) + 1) >> 1;
}

/* How different squares are from others after a vector, and that the search doesn't leave the picture */
static void
check_distances(void)
{
	enum { AROUND = 3 * SIDE };
	static uint8_t now[SIDE * PITCH], last[AROUND * AROUND];
	const int width = 1 + some(AROUND), height = 1 + some(AROUND), side = some(2) ? 16 : 8, loud = some(2);
	for (int i = 0; i < (int) sizeof(now); i++)
		now[i] = loud ? 255 * some(2) : 100 + some(20);
	for (int i = 0; i < (int) sizeof(last); i++)
		last[i] = loud ? 255 * some(2) : 100 + some(20);
	Hunt h = { .x = 16 * some((width + 15) / 16), .y = 16 * some((height + 15) / 16) };
	find_limits(&h, width, height);
	const Vector v = { QUARTER * ((int) some(8 * MOST_VECTOR) - 4 * MOST_VECTOR), QUARTER * ((int) some(8 * MOST_VECTOR) - 4 * MOST_VECTOR) };
	const int left = h.x + (v.x >> 3), top = h.y + (v.y >> 3), across = v.x / QUARTER & 3, down = v.y / QUARTER & 3;
	const int inside = h.x + 16 <= width && h.y + 16 <= height && left >= 0 && top >= 0 && left + 16 + !!across <= width && top + 16 + !!down <= height && abs(v.x) <= 8 * MOST_VECTOR && abs(v.y) <= 8 * MOST_VECTOR;
	if (is_possible_vector(&h, v) != inside)
		fail("a vector of %d, %d at %d, %d of %d x %d is%s possible", v.x, v.y, h.x, h.y, width, height, inside ? "n't" : "");
	if (!inside)
		return;
	int halves[2] = { 0 };
	for (int y = 0; y < side; y++) {
		for (int x = 0; x < side; x++) {
			const uint8_t *const p = last + (top + y) * AROUND + left + x;
			const int there = pixel_between(pixel_between(p[0], across ? p[1] : 0, across), down ? pixel_between(p[AROUND], across ? p[AROUND + 1] : 0, across) : 0, down);
			halves[y & 1] += abs(now[y * PITCH + x] - there);
		}
	}
	const int most = some(4) ? LOST : 2 * (int) some(side * side * 128), is = (side == 16 ? distance_of_16 : distance_of_8)(now, last + h.y * AROUND + h.x, AROUND, v, most);
	const int expected = halves[0] > most / 3 * 2 ? LOST : halves[0] + halves[1];
	if (is != expected)
		fail("%d x %d pixels differ by %d instead of %d after a vector of %d, %d", side, side, is, expected, v.x, v.y);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 300);
	aom_codec_ctx_t decoder;
	if (aom_codec_dec_init(&decoder, aom_codec_av1_dx(), NULL, 0)) {
		fail("libaom doesn't start");
		return finish();
	}
	for (int i = 0; i < 100 * n; i++) {
		check_transforms();
		check_forward();
		check_prices();
		check_distances();
		if (i % 10 == 0)
			check_colors();
		if (i % 100 == 0)
			check_search(), check_quarters();
	}
	for (int i = 0; i < n / 2; i++)
		check_again();
	for (int i = 0; i < n; i++)
		check_frame(&decoder);
	/* The largest changes that there can be */
	for (int i = 0; i < PATTERNS; i++) {
		for (int quality = 1; quality <= 100; quality += 33) {
			check(&decoder, 64 + i % 5, 64, quality, i & 1, !(i % 7), KINDS + i, 3, 0);
			check(&decoder, 64 + i % 5, 64, 1 + some(99), i & 1, !(i % 7), KINDS + i, 1, 0);
		}
	}
	for (int i = 0; i < n; i++) {
		wild = i % 4 != 0;
		const int most = i % 16 ? 100 : 300, wide = i % 20 == 0 ? 4000 + some(4193) : 1 + some(most);
		check(&decoder, wide, 1 + some(most), some(4) ? 1 + some(99) : 100, some(2), some(5) == 0, some(KINDS), some(2) ? 1 : 2 + some(5), 0);
		/* Superblocks that stay on all sides of one that changes */
		if (i % 8 == 0)
			check(&decoder, 129 + some(120), 129 + some(120), some(4) ? 1 + some(99) : 100, some(2), some(5) == 0, some(KINDS), 3 + some(4), 0);
		wild = some(3) != 0;
		if (i % 4 == 0)
			check(&decoder, 1 + some(260), 1 + some(260), some(2) ? 1 + some(99) : 100, some(2), some(5) == 0, some(KINDS), 6 + some(10), 1);
	}
	aom_codec_destroy(&decoder);
	printf("AV1: %d pictures\n", n);
	return finish();
}
