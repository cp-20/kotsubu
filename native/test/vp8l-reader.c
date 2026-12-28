/* vp8l-reader.c and alpha-reader.c against libwebp: random streams with every
 * feature of the format, what the encoder of libwebp makes from several kinds of
 * pictures, and damaged data. The room for groups of codes is much smaller here, so
 * that small pictures fill it. */
#include <webp/decode.h>
#include <webp/encode.h>
#include "src/dec/alphai_dec.h"
#include "src/dec/vp8li_dec.h"
#include "src/dsp/dsp.h"
#include "vp8l-stream.h"

static unsigned groups_room;
#define GROUPS_ROOM ((int) groups_room)
static unsigned worth_tables = 256;  /* pixels */
#define WORTH_TABLES worth_tables
#include "../vp8l-codes.h"
#include "../vp8l-symbols.h"
static long codes_read;              /* prefix codes */
static long tables_built;            /* those of groups for a loop */

static int
counted_code(Vp8lBits *b, PrefixCode *c, int alphabet)
{
	codes_read++;
	return read_prefix_code(b, c, alphabet);
}
static void
counted_tables(uint8_t *tables, Style style, int bits, const PrefixCode codes[CODES], const uint32_t *near)
{
	tables_built++;
	build_loop_tables(tables, style, bits, codes, near);
}
#define read_prefix_code counted_code
#define build_loop_tables counted_tables
#include "../vp8l-picture.c"
#undef read_prefix_code
#undef build_loop_tables
#include "../vp8l-reader.c"
#include "../alpha-reader.c"
#include "alpha.h"

static long accepted, refused, limited, read_again, styles[GREEN_AND_CACHE + 1];
static long large_tables[GREEN_AND_CACHE + 1]; /* How many of those had them? */
/* Pictures that the reader knows to be opaque, those with opaque literals only that left a loop, and opaque ones that
 * it has to look at */
static long known_opaque, left_opaque, unknown_opaque;
static long repeated;                 /* rows that came without their pixels */
static int careful;                  /* The data never uses unwritten places of the cache. */

/* A copy without a single byte behind it, for the sanitizer */
static uint8_t *
exact_copy(const uint8_t *data, size_t size)
{
	uint8_t *const copy = malloc(size ? size : 1);
	memcpy(copy, data, size);
	return copy;
}

static void
compare(const char *name, int w, int h, int good, int status, const uint8_t *expected, const uint8_t *got, size_t each, int whole)
{
	const size_t size = each * w * h;
	if (status != (good ? 0 : 422))
		fail("%s, %d x %d: status %d, but libwebp %s it", name, w, h, status, good ? "reads" : "refuses");
	else if (good && memcmp(expected, got, size)) {
		size_t at = 0;
		while (expected[at] == got[at])
			at++;
		fail("%s, %d x %d: other pixels from %d, %d on", name, w, h, (int) (at / each % w), (int) (at / each / w));
	}
	if (whole && !good)
		fail("%s, %d x %d: refused", name, w, h);
	accepted += good;
	refused += !good;
}

/* ---- Groups ---- */

/* What the groups of a picture need */
typedef struct {
	int refuse;                  /* The reader may not have room for them. */
	long again;                  /* the most groups that it may read once more */
} Need;

/* How many groups may be read again: as many as for a picture alone, or what others in its file have left */
static uint32_t
left_again(int w, int h)
{
	return some(2) ? most_again(w * h, 1) : some(500);
}

/* The rule in native/proofs/Spec/Limits.lean, with the room for groups that this test has.
 * The data is that of a picture without its chunk. */
static Need
needed(const uint8_t *data, size_t size, int w, int h, Vp8lKind kind, uint32_t most)
{
	const unsigned room = groups_room;
	uint32_t left = most;
	int status;
	Need n = { 0, 0 };
	groups_room = 1u << 24;
	Vp8lReader *const r = vp8l_open(data, size, w, h, kind, &left, &status);
	groups_room = room;
	if (!r)
		return n;
	const Vp8lPicture *const p = r->main;
	const Groups *const g = &p->groups;
	const int slots = room / (2 * (CODES_ROOM + CACHED_COLORS(p)) + (p->style == SIMPLE ? 0 : LOOP_TABLES_SIZE(p->style, 8)));
	if (g->count > slots) {
		char *const seen = malloc(g->count);
		for (uint32_t i = 0; i < g->tiles; i += g->across) {
			int some = 0;
			memset(seen, 0, g->count);
			for (uint32_t x = 0; x < g->across; x++) {
				some += !seen[g->index[i + x]];
				seen[g->index[i + x]] = 1;
			}
			n.again += some;
			n.refuse |= some > slots;
		}
		n.refuse |= n.again > (long) most;
		free(seen);
	}
	vp8l_close(r);
	return n;
}

/* Is it right that the reader refuses this for its limit? It also may not read the codes
 * of groups too often while it reads the rows. */
static int
too_large(const char *name, const Need *n, int status, long codes, uint32_t used)
{
	if (codes > CODES * n->again)
		fail("%s: %ld codes were read again, but only %ld groups are allowed", name, codes, n->again);
	if (!status && !n->refuse && used != (uint32_t) n->again)
		fail("%s: %u groups count, but %ld are read again", name, used, n->again);
	read_again += codes / CODES;
	if (status == 413 ? !n->refuse : !status && n->refuse)
		fail("%s: status %d, but the groups %s", name, status, n->refuse ? "need too much" : "fit");
	limited += status == 413;
	return status == 413;
}

/* ---- Pictures ---- */

static void
check_picture(const char *name, const uint8_t *data, size_t size, int whole)
{
	int w, h;
	if (!WebPGetInfo(data, size, &w, &h) || w > VP8L_MOST_SIDE || h > VP8L_MOST_SIDE || w * h > 1 << 24) {
		if (whole)
			fail("%s: no size", name);
		return;
	}
	const size_t row = 4 * (size_t) w;
	uint8_t *const expected = malloc(row * h), *const got = malloc(row * h), *const copy = exact_copy(data, size);
	const int good = !!WebPDecodeBGRAInto(data, size, expected, row * h, row);
	const uint32_t most = left_again(w, h);
	uint32_t again = most;
	int status;
	size_t stride;
	const long tables = tables_built;
	Vp8lReader *const r = vp8l_open(copy, size, w, h, VP8L_BGRA, &again, &status);
	/* A picture can turn out to need another kind of them. */
	if (tables_built - tables > 2 * (long) w * h / (long) WORTH_TABLES)
		fail("%s, %d x %d: %ld tables are too many for so few pixels", name, w, h, tables_built - tables);
	const int looped = r && r->main->style != SIMPLE;
	int known = 0, all = 1;
	const long codes = codes_read;
	for (int y = 0, count; !status && y < h; y += count) {
		const uint8_t *const rows = vp8l_rows(r, &count, &stride);
		if (rows && (count < 1 || count > h - y)) {
			fail("%s: %d rows after %d of %d", name, count, y, h);
			break;
		}
		status = rows ? 0 : 422;
		repeated += rows && !stride ? count : 0;
		const int opaque = rows && vp8l_opaque(r);
		if (opaque && y && !known)
			fail("%s, %d x %d: suddenly opaque in row %d", name, w, h, y);
		for (int i = 0; rows && i < count; i++) {
			memcpy(got + (y + i) * row, rows + i * stride, row);
			for (int x = 0; x < w; x++)
				if (rows[i * stride + 4 * x + 3] != 255) {
					if (opaque)
						fail("%s, %d x %d: row %d isn't opaque", name, w, h, y + i);
					all = 0;
				}
		}
		known = y ? known + opaque : opaque;
		if (rows && y + count == h) {
			known_opaque += opaque;
			left_opaque += !opaque && looped && r->main->opaque;
			unknown_opaque += all && !opaque;
		}
	}
	if (r) {
		styles[r->main->style]++;
		large_tables[r->main->style] += r->main->look_up > 8;
	}
	if (whole && careful && looped && r->main->style == SIMPLE)
		fail("%s, %d x %d: left the loop", name, w, h);
	vp8l_close(r);
	const long twice = codes_read - codes;
	const Need need = needed(copy, size, w, h, VP8L_BGRA, most);
	if (!too_large(name, &need, status, twice, most - again))
		compare(name, w, h, good, status, expected, got, 4, whole);
	free(expected);
	free(got);
	free(copy);
}

/* ---- Transparency ---- */

static long behind;

/* Read the data of an ALPH chunk, some rows at a time. */
static void
check_alpha(const char *name, const uint8_t *data, size_t size, int w, int h, int whole)
{
	uint8_t *const expected = malloc((size_t) w * h), *const got = malloc((size_t) w * h), *const copy = exact_copy(data, size);
	ALPHDecoder a = { .width = w, .height = h, .output = expected };
	int good = size > 1 && (*data & 3) <= 1;
	a.method = good ? *data & 3 : 0;
	a.filter = good ? *data >> 2 & 3 : 0;
	if (!VP8InitIo(&a.io))
		abort();
	VP8FiltersInit();
	a.io.opaque = &a;
	a.io.width = a.io.crop_right = w;
	a.io.height = a.io.crop_bottom = h;
	if (good && a.method == ALPHA_NO_COMPRESSION) {
		good = size - 1 >= (size_t) w * h;
		for (int y = 0; good && y < h; y++)
			WebPUnfilters[a.filter](y ? expected + (size_t) (y - 1) * w : NULL, data + 1 + (size_t) y * w, expected + (size_t) y * w, w);
	}
	else if (good) {
		good = VP8LDecodeAlphaHeader(&a, data + 1, size - 1) && VP8LDecodeAlphaImageStream(&a, h);
		VP8LDelete(a.vp8l_dec);
	}
	int status;
	const int rows_most = 1 + some(25);
	const uint32_t most = left_again(w, h);
	uint32_t again = most;
	AlphaReader *const r = alpha_open(copy, size, w, h, rows_most, &again, &status);
	const long codes = codes_read;
	for (int y = 0, count; !status && y < h; y += count) {
		count = 1 + some(smaller(rows_most, h - y));
		const uint8_t *const rows = alpha_rows(r, count);
		status = rows ? 0 : 422;
		if (rows)
			memcpy(got + (size_t) y * w, rows, (size_t) count * w);
	}
	const int cut = cut_alpha(r);
	behind += cut;
	if (r && r->packed)
		styles[r->packed->main->style]++;
	alpha_close(r);
	const long twice = codes_read - codes;
	Need need = { 0, 0 };
	if (size > 1 && (*copy & 3) == 1)
		need = needed(copy + 1, size - 1, w, h, VP8L_GREEN, most);
	if (!too_large(name, &need, status, twice, most - again) && (whole || !cut))
		compare(name, w, h, good, status, expected, got, 1, whole);
	free(expected);
	free(got);
	free(copy);
}

/* Flip some bits, and sometimes forget the end. */
static void
damage(uint8_t *data, size_t *size, int cut)
{
	for (int n = cut == 2 ? 0 : 1 + some(3); n--;)
		data[some(*size)] ^= 1 << some(8);
	if (cut)
		*size = cut == 2 ? *size - 1 - some(smaller(*size, 3)) : some(*size + 1);
}

/* Check data, and what remains of it after some damage. For pictures, h is 0. */
static void
check(const char *name, const uint8_t *data, size_t size, int w, int h)
{
	for (int k = 0; k < 5; k++) {
		uint8_t *const copy = exact_copy(data, size);
		size_t left = size;
		if (k)
			damage(copy, &left, k == 3 ? 1 : k == 4 ? 2 : 0);
		if (h)
			check_alpha(name, copy, left, w, h, !k);
		else
			check_picture(name, copy, left, !k);
		free(copy);
	}
}

/* ---- What the encoder makes ---- */

static uint8_t
near_level(int v)
{
	return v < 0 ? 0 : v > 255 ? 255 : v;
}

/* Pictures like a photo, a drawing with a few colors, text, or a smooth one with
 * transparent parts */
static void
paint(uint32_t *pixels, int w, int h)
{
	const int kind = some(5), colors = 1 + some(some(2) ? 300 : 20), noise = 1 + some(24);
	uint32_t *const palette = malloc(colors * sizeof(*palette));
	const uint32_t opaque = some(3) ? 0xff000000 : 0;
	for (int i = 0; i < colors; i++)
		palette[i] = opaque | some(1u << 31) * 2;
	uint32_t color = palette[0];
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			uint32_t *const p = &pixels[(size_t) y * w + x];
			if (kind <= 1) {
				/* Slopes with noise, and sometimes a rectangle */
				uint32_t c = 0;
				for (int k = 0; k < 4; k++)
					c |= (uint32_t) near_level(40 * k + x * (k + 1) * 60 / w + y * 90 / h + (int) some(noise) - noise / 2) << 8 * k;
				*p = kind && x > w / 3 && y > h / 2 && x < w / 2 ? palette[1 % colors] : c | opaque;
			}
			else if (kind == 2) {
				if (some(20) == 0)
					color = palette[some(colors)];
				*p = y && some(3) == 0 ? p[-w] : color;
			}
			else if (kind == 3)
				*p = palette[(x / 5 * 7 + y / 9 * 3) % colors];
			else
				*p = (uint32_t) near_level((x - w / 2) * 8) << 24 | (some(40) ? 0x406080 : some(1 << 24));
		}
	free(palette);
}

/* Many rows repeat the one before, or all but one pixel. */
static void
repeat_rows(uint32_t *pixels, int w, int h)
{
	for (int y = 1; y < h; y += some(4))
		for (int end = smaller(y + 1 + some(40), h); y < end; y++) {
			uint32_t *const row = pixels + (size_t) y * w;
			memcpy(row, row - w, sizeof(*row) * w);
			if (some(16) == 0)
				row[some(w)] = pixels[some(w)];
		}
}

static void
check_encoder(int w, int h, int method, int steady)
{
	WebPConfig config;
	WebPPicture picture;
	WebPMemoryWriter writer;
	WebPMemoryWriterInit(&writer);
	if (!WebPConfigInit(&config) || !WebPPictureInit(&picture))
		abort();
	config.lossless = config.exact = 1;
	config.method = method;
	config.quality = some(101);
	picture.use_argb = 1;
	picture.width = w;
	picture.height = h;
	picture.writer = WebPMemoryWrite;
	picture.custom_ptr = &writer;
	if (!WebPPictureAlloc(&picture) || picture.argb_stride != w)
		abort();
	paint(picture.argb, w, h);
	if (steady)
		repeat_rows(picture.argb, w, h);
	if (some(3) == 0)
		for (int i = 0; i < w * h; i++)
			picture.argb[i] = 0xff000000 | (picture.argb[i] & 0xff00);
	if (!WebPEncode(&config, &picture))
		abort();
	WebPPictureFree(&picture);
	/* The file has only one chunk. */
	careful = 1;
	check("encoded", writer.mem + 20, writer.size - 20, 0, 0);
	/* Behind the five bytes with the size, it's the same for transparency. */
	writer.mem[24] = 1 | some(4) << 2;
	check("encoded transparency", writer.mem + 24, writer.size - 24, w, h);
	WebPMemoryWriterClear(&writer);
}

/* ---- Random streams ---- */

static void
check_stream(int w, int h, const Habits *a)
{
	bits = 0;
	put(0x2f, 8);
	put(w - 1, 14);
	put(h - 1, 14);
	put(some(2), 4);
	put_stream(w, h, a);
	/* WebPGetInfo() refuses less than 12 bytes, even if they are a picture. */
	while (bits < 12 * 8)
		put(0, 8);
	careful = a->careful;
	check("random", file, bits / 8, 0, 0);
}

static void
check_levels(int w, int h, const Habits *a)
{
	bits = 0;
	const int raw = some(6) == 0;
	put(!raw | some(4) << 2 | some(16) << 4, 8);
	if (raw)
		for (int i = 0; i < w * h; i++)
			put(some(256), 8);
	else
		put_stream(w, h, a);
	check("transparency", file, bits / 8, w, h);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 300);
	/* A picture that is larger than the part which stays in memory */
	groups_room = 4 << 20;
	const Habits large = { .groups = 400 + some(200), .reach = 40 };
	check_stream(1500, 1100 + some(300), &large);
	/* The largest sides */
	check_stream(VP8L_MOST_SIDE, 90 + some(10), &large);
	check_levels(VP8L_MOST_SIDE, 90 + some(10), &large);
	check_stream(1 + some(9), VP8L_MOST_SIDE, &large);
	check_levels(1 + some(9), VP8L_MOST_SIDE, &large);
	/* Repeated rows in such pictures, where the memory can begin behind the row before */
	check_encoder(1500, 1100 + some(300), 0, 1);
	check_encoder(VP8L_MOST_SIDE, 90 + some(10), 0, 1);
	check_stream(VP8L_MOST_SIDE, 90 + some(10), &(Habits) { .reach = 40, .steady = 1 });
	for (int i = 0; i < count; i++) {
		const int big = some(4) == 0, w = 1 + some(big ? 500 : 70), h = 1 + some(big ? 300 : 70);
		const Habits a = { .plain = some(3) == 0, .groups = 1 + some(some(4) ? 12 : 100), .reach = some(2) ? 40 : 1 + some(40),
			.calm = some(2), .careful = some(3), .green = some(3) == 0, .opaque = some(3) == 0 };
		groups_room = 22000 * (1 + some(6));
		/* Most loops also have to read small pictures. */
		worth_tables = some(4) ? 1 : 256;
		check_stream(w, h, &a);
		check_levels(w, h, &a);
		check_encoder(w, h, some(7), some(2));
		check_stream(w, h, &(Habits) { .plain = a.plain, .groups = 1, .reach = a.reach, .calm = a.calm, .green = a.green, .opaque = a.opaque, .steady = 1 });
		/* Many things only happen at the start of a picture. */
		for (int k = 0; k < 20; k++)
			check_stream(1 + some(12), 1 + some(12), &(Habits) { .groups = 1 + some(3), .reach = 1 + some(40), .calm = some(2), .green = some(2), .opaque = some(2) });
	}
	printf("vp8l-reader: %ld pictures read, %ld refused, %ld copies (%ld far), %ld ended behind the data\n",
		accepted, refused, copies, far_copies, behind);
	printf("groups: %ld read again, %ld pictures with too many, %ld codes with a single length\n", read_again, limited, flat_codes);
	printf("pictures without a loop: %ld, with colors: %ld, only green: %ld, with a cache: %ld, and only green: %ld\n",
		styles[SIMPLE], styles[WHOLE_COLORS], styles[ONLY_GREEN], styles[COLORS_AND_CACHE], styles[GREEN_AND_CACHE]);
	printf("opaque pictures: %ld known, %ld unknown, and %ld had to leave a loop\n", known_opaque, unknown_opaque, left_opaque);
	if (count >= 60 && (!known_opaque || !left_opaque))
		fail("no picture is known to be opaque, or all of them");
	printf("rows that repeat the one before: %ld\n", repeated);
	if (!repeated)
		fail("no row is known to repeat the one before");
	/* All loops have two sizes of tables, and both have to be tested. */
	for (int i = WHOLE_COLORS; i <= GREEN_AND_CACHE; i++)
		if (count >= 300 && (!large_tables[i] || large_tables[i] == styles[i]))
			fail("style %d: %ld of %ld pictures with large tables", i, large_tables[i], styles[i]);
	free(file);
	return finish();
}
