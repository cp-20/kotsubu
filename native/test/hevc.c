/* Checks our reader for HEIC files: streams from x265, which say what the sums of their samples are, and files with cells of these,
 * also damaged ones. hevc.bin has the streams, for many settings of the encoder and all kinds of samples. They show patterns. The
 * last two are the same picture without losses, with blocks of 16 and of 64 pixels. */
#include <time.h>
#include "check.h"
#include "../avif-cell.h"
#include "../avif-reader.h"
#include "../hevc/decoder.h"
#include "../hevc/parse.h"

#pragma clang diagnostic ignored "-Wc23-extensions"
static const uint8_t packed[] = {
#embed "hevc.bin"
};

/* The units of a stream, each after 4 bytes with its size: first what describes the picture */
typedef struct {
	uint8_t *data;
	uint32_t size, sets;
	HevcInfo info;
	/* The sums for each plane, and their kind */
	uint8_t sums[3][16];
	int method;
} Stream;

static Stream streams[256];
static int count;

static uint32_t
four(const uint8_t *p)
{
	return (uint32_t) p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
}

static void
put_four(uint8_t *p, uint32_t value)
{
	for (int i = 0; i < 4; i++)
		p[i] = value >> (24 - 8 * i);
}

static double
now(void)
{
	struct timespec t;
	clock_gettime(CLOCK_MONOTONIC, &t);
	return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

/* Section D.3.19 */
static void
read_sums(Stream *s, const uint8_t *unit, uint32_t size)
{
	uint8_t b[64] = { 0 };
	int n = 0;
	for (uint32_t i = 4; i < size && n < 64; i++)
		if (i < 6 || unit[i] != 3 || unit[i - 1] || unit[i - 2])
			b[n++] = unit[i];
	s->method = b[0];
	const int bytes = b[0] == 0 ? 16 : b[0] == 1 ? 2 : 4;
	for (int i = 0; i < 3; i++)
		memcpy(s->sums[i], b + 1 + i * bytes, bytes);
}

/* Finds the units behind 00 00 01. */
static void
add_stream(const uint8_t *p, uint32_t size)
{
	Stream *const s = &streams[count++];
	s->data = malloc(size + 64);
	for (uint32_t at = 0; at + 3 < size;) {
		if (p[at] || p[at + 1] || p[at + 2] != 1) {
			at++;
			continue;
		}
		const uint32_t from = at + 3;
		for (at = from; at < size && (at + 2 >= size || p[at] || p[at + 1] || p[at + 2] > 1);)
			at++;
		const int kind = p[from] >> 1 & 63;
		if (kind == 40 && p[from + 2] == 132)
			read_sums(s, p + from, at - from);
		if (kind > 34)
			continue;
		put_four(s->data + s->size, at - from);
		memcpy(s->data + s->size + 4, p + from, at - from);
		s->size += 4 + at - from;
		if (kind >= 32)
			s->sets = s->size;
	}
}

/* ---- Sums of samples ---- */

/* RFC 1321 */
static void
md5(const uint8_t *data, size_t n, uint8_t out[16])
{
	static const uint8_t turns[4][4] = { { 7, 12, 17, 22 }, { 5, 9, 14, 20 }, { 4, 11, 16, 23 }, { 6, 10, 15, 21 } };
	uint32_t h[4] = { 0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476 };
	const size_t all = (n + 8) / 64 * 64 + 64;
	uint8_t *const m = calloc(all, 1);
	memcpy(m, data, n);
	m[n] = 128;
	const uint64_t bits = 8 * (uint64_t) n;
	memcpy(m + all - 8, &bits, 8);
	for (size_t at = 0; at < all; at += 64) {
		uint32_t w[16], a = h[0], b = h[1], c = h[2], d = h[3];
		memcpy(w, m + at, 64);
		for (int i = 0; i < 64; i++) {
			const int r = i / 16, place = (r == 0 ? i : r == 1 ? 5 * i + 1 : r == 2 ? 3 * i + 5 : 7 * i) & 15, turn = turns[r][i & 3];
			uint32_t f = r == 0 ? (b & c) | (~b & d) : r == 1 ? (d & b) | (~d & c) : r == 2 ? b ^ c ^ d : c ^ (b | ~d);
			f += a + (uint32_t) floor(fabs(sin(i + 1)) * 4294967296.0) + w[place];
			a = d;
			d = c;
			c = b;
			b += f << turn | f >> (32 - turn);
		}
		h[0] += a;
		h[1] += b;
		h[2] += c;
		h[3] += d;
	}
	memcpy(out, h, 16);
	free(m);
}

static void
check_plane(const Stream *s, int number, int plane, const void *samples, int stride, int wide, int w, int h)
{
	const int bytes = s->info.bits[plane > 0] > 8 ? 2 : 1;
	uint8_t *const all = malloc((size_t) w * h * bytes), sum[16] = { 0 };
	uint32_t added = 0, rest = 0xffff;
	size_t n = 0;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int value = wide ? ((const uint16_t *) samples)[y * stride + x] : ((const uint8_t *) samples)[y * stride + x];
			for (int i = 0; i < bytes; i++) {
				const int byte = value >> (8 * i) & 255;
				all[n++] = byte;
				added += byte ^ ((x ^ y ^ x >> 8 ^ y >> 8) & 255);
				for (int bit = 7; bit >= 0; bit--)
					rest = (rest << 1 | (byte >> bit & 1)) ^ (rest >> 15 & 1 ? 0x11021 : 0);
			}
		}
	for (int i = 0; i < 16; i++)
		rest = rest << 1 ^ (rest >> 15 & 1 ? 0x11021 : 0);
	if (s->method == 0)
		md5(all, n, sum);
	else if (s->method == 1)
		put_four(sum, rest << 16);
	else
		put_four(sum, added);
	if (memcmp(sum, s->sums[plane], s->method == 0 ? 16 : s->method == 1 ? 2 : 4))
		fail("stream %d: plane %d has another sum", number, plane);
	free(all);
}

/* ---- Bins ---- */

/* The encoder of section 9.3.5, which is as simple as possible */
typedef struct {
	uint8_t *data;
	uint32_t size;
	int low, range, waiting, first, bits, byte;
} Writer;

static void
write_bit(Writer *w, int bit)
{
	w->byte = 2 * w->byte + bit;
	if (++w->bits < 8)
		return;
	/* Two zeros can't have a small number behind them. */
	if (w->size > 1 && w->byte < 4 && !w->data[w->size - 1] && !w->data[w->size - 2])
		w->data[w->size++] = 3;
	w->data[w->size++] = w->byte;
	w->bits = w->byte = 0;
}

static void
write_sure_bit(Writer *w, int bit)
{
	if (w->first)
		w->first = 0;
	else
		write_bit(w, bit);
	for (; w->waiting; w->waiting--)
		write_bit(w, !bit);
}

/* Moves by one bit. */
static void
move_on(Writer *w)
{
	if (w->low >= 512) {
		w->low -= 512;
		write_sure_bit(w, 1);
	} else if (w->low < 256) {
		write_sure_bit(w, 0);
	} else {
		w->low -= 256;
		w->waiting++;
	}
	w->low *= 2;
	w->range *= 2;
}

static void
write_bin(Writer *w, int state, int usual)
{
	const int rare = __builtin_rotateleft32(hevc_parts[state], w->range >> 3 & 24) >> 23 & 255;
	w->range -= rare;
	if (!usual) {
		w->low += w->range;
		w->range = rare;
	}
	while (w->range < 256)
		move_on(w);
}

static void
write_equal(Writer *w, int bin)
{
	/* The number becomes twice as large instead of half of the range. */
	w->low = 2 * w->low + bin * w->range;
	if (w->low >= 1024) {
		w->low -= 1024;
		write_sure_bit(w, 1);
	} else if (w->low < 512) {
		write_sure_bit(w, 0);
	} else {
		w->low -= 512;
		w->waiting++;
	}
}

static void
write_end(Writer *w, int ends)
{
	w->range -= 2;
	if (ends) {
		w->low += w->range;
		w->range = 2;
	}
	while (w->range < 256)
		move_on(w);
	if (!ends)
		return;
	write_sure_bit(w, w->low >> 9);
	write_bit(w, w->low >> 8 & 1);
	write_bit(w, 1);
	while (w->bits)
		write_bit(w, 0);
}

/* Parts of data with random bins, one after the other. The places where they begin are not written down. */
static void
check_bins(void)
{
	enum { PARTS = 40, MOST = 60 };
	static Lane lane;
	static uint8_t data[PARTS * 200];
	struct {
		uint8_t kind, state, bins;
		uint32_t values;
	} all[PARTS][MOST];
	int count[PARTS];
	Writer w = { .data = data };
	for (int i = 0; i < PARTS; i++) {
		w.low = w.waiting = 0;
		w.range = 510;
		w.first = 1;
		count[i] = some(MOST);
		for (int k = 0; k < count[i]; k++) {
			/* Many parts end with as many bins as can be read at once, because few bits are left then. */
			const int full = k == count[i] - 1 && some(2), kind = all[i][k].kind = full ? 1 : some(8);
			const int bins = all[i][k].bins = full ? AHEAD : 1 + some(AHEAD), state = all[i][k].state = some(252);
			all[i][k].values = some(1 << bins);
			if (kind == 0)
				write_end(&w, 0);
			else if (kind < 3)
				for (int j = bins - 1; j >= 0; j--)
					write_equal(&w, all[i][k].values >> j & 1);
			else
				write_bin(&w, state, all[i][k].values &= 1);
		}
		write_end(&w, 0);
		write_end(&w, 1);
	}
	lane.data = memcpy(malloc(w.size), data, w.size);
	lane.size = w.size;
	hevc_start_data(&lane, 0);
	for (int i = 0; i < PARTS; i++) {
		for (int k = 0; k < count[i]; k++) {
			const int kind = all[i][k].kind, state = all[i][k].state;
			uint32_t is, should = all[i][k].values;
			if (kind == 0) {
				is = hevc_is_end(&lane);
				should = 0;
			} else if (kind < 3) {
				is = equal_bins(&lane.bins, lane.bytes, all[i][k].bins);
			} else {
				uint8_t now = state;
				is = decide_and_keep(&lane.bins, lane.bytes, &now);
				should = (should ? hevc_next[state] >> 8 : hevc_next[state]) & 1;
			}
			if (is != should)
				fail("part %d: %u instead of %u for bin %d of kind %d", i, is, should, k, kind);
		}
		if (hevc_is_end(&lane) || !hevc_is_end(&lane))
			fail("part %d has another end", i);
		hevc_next_data(&lane);
	}
	free((void *) lane.data);
}

/* ---- Streams alone ---- */

/* Returns the status. Only the sums of whole streams are checked. */
static int
decode(Stream *s, int number, const uint8_t *data, uint32_t size, int rough, int check)
{
	const HevcSource source = { .data = data, .size = size };
	HevcDecoder *d;
	HevcInfo i;
	const int status = hevc_open(&d, &i, &source, rough, NULL);
	if (status) {
		hevc_free(d);
		return status;
	}
	/* Each row ends in memory of its own, so that reading behind it is an error. */
	const int wide = i.bits[0] > 8 || i.bits[1] > 8, half_w = i.chroma == 1 || i.chroma == 2, half_h = i.chroma == 1;
	const int whole = ((i.w + 15) & ~15) + 32, rows = (i.h + i.side - 1) / i.side * i.side;
	void *planes[3] = { 0 }, *memory[3] = { 0 };
	const int stride[3] = { whole, whole >> half_w, whole >> half_w };
	for (int k = 0; k < (i.chroma ? 3 : 1); k++) {
		memory[k] = malloc(((size_t) stride[k] * ((rows + HEVC_LATE) >> (k ? half_h : 0)) + 16) << wide);
		planes[k] = (uint8_t *) memory[k] + (((size_t) stride[k] * (HEVC_LATE >> (k ? half_h : 0)) + 16) << wide);
	}
	for (int y = 0; y < rows; y += i.side) {
		void *at[3] = { 0 };
		for (int k = 0; k < (i.chroma ? 3 : 1); k++)
			at[k] = (uint8_t *) planes[k] + (((size_t) stride[k] * (y >> (k ? half_h : 0))) << wide);
		hevc_rows(d, at, stride);
	}
	hevc_free(d);
	s->info = i;
	for (int k = 0; k < (i.chroma ? 3 : 1); k++) {
		if (check)
			check_plane(s, number, k, planes[k], stride[k], wide, i.w >> (k ? half_w : 0), i.h >> (k ? half_h : 0));
		free(memory[k]);
	}
	return 0;
}

/* ---- Files ---- */

typedef struct {
	uint8_t *data;
	uint32_t size, room;
	uint32_t open[16];
	int depth;
} File;

static void
add(File *f, const void *p, uint32_t n)
{
	while (f->size + n > f->room)
		f->data = realloc(f->data, f->room = 2 * f->room + 256);
	if (p)
		memcpy(f->data + f->size, p, n);
	else
		memset(f->data + f->size, 0, n);
	f->size += n;
}

static void
put_number(File *f, uint32_t value, int bytes)
{
	uint8_t b[4];
	put_four(b, value);
	add(f, b + 4 - bytes, bytes);
}

/* Begins a box. With a version, it has that and its flags. */
static void
box(File *f, const char *type, int version, int flags)
{
	f->open[f->depth++] = f->size;
	put_number(f, 0, 4);
	add(f, type, 4);
	if (version >= 0)
		put_number(f, version << 24 | flags, 4);
}

static void
end(File *f)
{
	const uint32_t at = f->open[--f->depth];
	put_four(f->data + at, f->size - at);
}

static void
end_all(File *f, int depth)
{
	while (f->depth > depth)
		end(f);
}

enum { MOST_CELLS = 9 };

/* A picture, or a grid of the same picture, or some of them on top of each other, and maybe a mask from another stream */
typedef struct {
	const Stream *picture, *mask;
	/* 0: alone, 1: a grid, 2: a pile, 3: another name for the picture */
	int kind, across, down, w, h;
	int turned, mirrored, cut;
	/* If it isn't NULL, every second column of a grid has this one. */
	const Stream *other;
	/* Does each cell have data of its own, as in photos? */
	int spread;
} Kind;

static void
describe(File *f, const Stream *s)
{
	box(f, "hvcC", -1, 0);
	static const uint8_t head[22] = { 1, [21] = 3 };
	add(f, head, 22);
	int units = 0;
	for (uint32_t at = 0; at < s->sets; at += 4 + four(s->data + at))
		units++;
	put_number(f, units, 1);
	for (uint32_t at = 0; at < s->sets; at += 4 + four(s->data + at)) {
		const uint32_t size = four(s->data + at);
		put_number(f, s->data[at + 4] >> 1 & 63, 1);
		put_number(f, 1, 2);
		put_number(f, size, 2);
		add(f, s->data + at + 4, size);
	}
	end(f);
}

static void
size_box(File *f, int w, int h)
{
	box(f, "ispe", 0, 0);
	put_number(f, w, 4);
	put_number(f, h, 4);
	end(f);
}

static int
cell_of_other(const Kind *k, int i)
{
	return k->other && k->kind == 1 && i <= k->across * k->down && (i - 1) % k->across % 2;
}

static File
make_file(const Kind *k)
{
	File f = { 0 };
	const Stream *const s = k->picture, *const m = k->mask;
	const int w = s->info.w - s->info.hidden[0] - s->info.hidden[1], h = s->info.h - s->info.hidden[2] - s->info.hidden[3];
	const int cells = k->kind == 0 ? 1 : k->kind == 3 ? 1 : k->across * k->down, top = k->kind ? cells + 1 : 1;
	box(&f, "ftyp", -1, 0);
	add(&f, "heic\0\0\0\0mif1heic", 16);
	end(&f);
	box(&f, "meta", 0, 0);
	box(&f, "hdlr", 0, 0);
	add(&f, "\0\0\0\0pict\0\0\0\0\0\0\0\0\0\0\0\0", 21);
	end(&f);
	box(&f, "pitm", 0, 0);
	put_number(&f, top, 2);
	end(&f);
	/* The cells are 1, 2, ..., then there is what has them, and the mask is the last one. */
	const int items = top + !!m;
	box(&f, "iinf", 0, 0);
	put_number(&f, items, 2);
	for (int i = 1; i <= items; i++) {
		box(&f, "infe", 2, i != top);
		put_number(&f, i, 2);
		put_number(&f, 0, 2);
		add(&f, i == top && k->kind ? k->kind == 1 ? "grid" : k->kind == 2 ? "iovl" : "iden" : "hvc1", 5);
		end(&f);
	}
	end(&f);
	box(&f, "iref", 0, 0);
	if (k->kind) {
		box(&f, "dimg", -1, 0);
		put_number(&f, top, 2);
		put_number(&f, cells, 2);
		for (int i = 1; i <= cells; i++)
			put_number(&f, i, 2);
		end(&f);
	}
	if (m) {
		box(&f, "auxl", -1, 0);
		put_number(&f, items, 2);
		put_number(&f, 1, 2);
		put_number(&f, top, 2);
		end(&f);
	}
	end(&f);
	box(&f, "iprp", -1, 0);
	box(&f, "ipco", -1, 0);
	size_box(&f, w, h);
	describe(&f, s);
	size_box(&f, k->w, k->h);
	box(&f, "irot", -1, 0);
	put_number(&f, k->turned, 1);
	end(&f);
	box(&f, "imir", -1, 0);
	put_number(&f, k->mirrored & 1, 1);
	end(&f);
	box(&f, "clap", -1, 0);
	for (int i = 0; i < 2; i++) {
		put_number(&f, i ? k->h / 2 + 1 : k->w / 2 + 1, 4);
		put_number(&f, 1, 4);
	}
	for (int i = 0; i < 2; i++) {
		put_number(&f, 0, 4);
		put_number(&f, 1, 4);
	}
	end(&f);
	if (m) {
		size_box(&f, m->info.w - m->info.hidden[0] - m->info.hidden[1], m->info.h - m->info.hidden[2] - m->info.hidden[3]);
		describe(&f, m);
		box(&f, "auxC", 0, 0);
		add(&f, "urn:mpeg:hevc:2015:auxid:1", 27);
		end(&f);
	}
	if (k->other)
		describe(&f, k->other);
	end(&f);
	box(&f, "ipma", 0, 0);
	put_number(&f, items, 4);
	for (int i = 1; i <= items; i++) {
		uint8_t of[8];
		int n = 0;
		if (m && i == items) {
			of[n++] = 7;
			of[n++] = 8;
			of[n++] = 9;
		} else {
			of[n++] = i == top ? 3 : 1;
			if (i != top || !k->kind)
				of[n++] = !cell_of_other(k, i) ? 2 : m ? 10 : 7;
			if (i == top && k->cut)
				of[n++] = 6;
			if (i == top && k->turned)
				of[n++] = 4;
			if (i == top && k->mirrored)
				of[n++] = 5;
		}
		put_number(&f, i, 2);
		put_number(&f, n, 1);
		add(&f, of, n);
	}
	end(&f);
	end(&f);
	box(&f, "iloc", 1, 0);
	put_number(&f, 0x4400, 2);
	put_number(&f, items, 2);
	uint32_t places[MOST_CELLS + 2];
	for (int i = 1; i <= items; i++) {
		const int whole = i == top && k->kind;
		const Stream *const a = m && i == items ? m : cell_of_other(k, i) ? k->other : s;
		put_number(&f, i, 2);
		put_number(&f, whole, 2);
		put_number(&f, 0, 2);
		put_number(&f, 1, 2);
		places[i - 1] = f.size;
		put_number(&f, 0, 4);
		put_number(&f, whole ? k->kind == 1 ? 8 : k->kind == 2 ? 18 + 4 * cells : 0 : a->size - a->sets, 4);
	}
	end(&f);
	box(&f, "idat", -1, 0);
	if (k->kind == 1) {
		put_number(&f, 0, 2);
		put_number(&f, k->down - 1, 1);
		put_number(&f, k->across - 1, 1);
		put_number(&f, k->w, 2);
		put_number(&f, k->h, 2);
	} else if (k->kind == 2) {
		put_number(&f, 0, 2);
		for (int i = 0; i < 4; i++)
			put_number(&f, some(65536), 2);
		put_number(&f, k->w, 2);
		put_number(&f, k->h, 2);
		for (int i = 0; i < 2 * cells; i++)
			put_number(&f, (int) some(60) - 20, 2);
	}
	end(&f);
	end(&f);
	box(&f, "mdat", -1, 0);
	for (int i = 1; i <= items; i++) {
		const Stream *const a = m && i == items ? m : cell_of_other(k, i) ? k->other : s;
		if (i == top && k->kind)
			continue;
		if (i == 1 || a == m || k->other || k->spread)
			add(&f, a->data + a->sets, a->size - a->sets);
		put_four(f.data + places[i - 1], f.size - (a->size - a->sets));
	}
	end_all(&f, 0);
	return f;
}

/* The pixels of a file, whose data ends where its memory does */
static int
read_file(AvifStill *still, const File *f, int w, int h, int place)
{
	uint8_t *const data = memcpy(malloc(f->size ? f->size : 1), f->data, f->size);
	*still = (AvifStill) { .bound_w = w, .bound_h = h, .kernel = KERNEL_LANCZOS, .place_x = place, .place_y = place };
	const int status = read_avif(still, data, f->size);
	free(data);
	return status;
}

/* How many files others could decode, and how many of these could begin before all of their bytes were there */
static int joined, later;

/* The same picture, if every cell of it goes through a piece of memory, as between threads. Other files are fine, too. */
static void
check_joined(const File *f, int number, int status, const AvifStill *still, int w, int h, int place)
{
	uint8_t *const data = memcpy(malloc(f->size ? f->size : 1), f->data, f->size);
	JoinedStill s = { .still = { .bound_w = w, .bound_h = h, .kernel = KERNEL_LANCZOS, .place_x = place, .place_y = place } };
	/* As if the file were still coming, or all at once. Nobody knows the size then, only that it isn't larger than this. */
	const uint32_t guess = f->size + some(3) * 1000;
	uint32_t here = !f->size || some(2) ? f->size : 1 + some(f->size), opened = 0;
	uint8_t *part = memcpy(malloc(here ? here : 1), data, here);
	int got = join_open(&s, part, here, here < f->size ? guess : f->size);
	while (got == 103 && here < f->size) {
		join_close(&s);
		free(part);
		here += 1 + some(f->size - here);
		part = memcpy(malloc(here), data, here);
		s.still = (AvifStill) { .bound_w = w, .bound_h = h, .kernel = KERNEL_LANCZOS, .place_x = place, .place_y = place };
		got = join_open(&s, part, here, guess);
	}
	opened = here;
	const int early = !got && here < f->size;
	later += early;
	if (!got)
		got = join_rows(&s, 0);
	for (int row = s.row; got == 102; row++) {
		if (row >= s.end)
			fail("file %d: no row %d of cells", number, row);
		for (int i = s.from; i < s.to && got == 102; i++) {
			WholeCell *c = NULL, *copy = NULL;
			int bad = row < s.end ? join_cell(&s, row, i) : 422;
			const uint64_t at = s.copy ? 0 : s.data - part;
			if (!bad)
				bad = at + s.size > f->size ? 422 : cell_whole(&c, s.copy ? s.copy : data + at, s.size, (Choice) { s.sets, s.sets_size, NULL }, s.cell_w, s.cell_h, s.rough, s.less);
			if (c)
				copy = memcpy(malloc(c->size), c, c->size);
			got = bad ? bad : join_take(&s, i, copy, c->size) ? 422 : 102;
			free(c);
			free(copy);
		}
		if (got == 102)
			got = join_rows(&s, 1);
	}
	if (!got && opened < f->size && !join_fits(&s, f->size))
		got = 413;
	/* Whoever has begun early can't go back. */
	if (early && got && got != status)
		fail("file %d: status %d from single cells, not %d", number, got, status);
	const AvifStill *const a = &s.still;
	joined += !got;
	if (!got && (status || a->width != still->width || a->height != still->height || a->source_w != still->source_w || a->source_h != still->source_h ||
		memcmp(a->pixels, still->pixels, (size_t) 4 * a->width * a->height) || memcmp(a->colors.numbers, still->colors.numbers, 2) || a->colors.size != still->colors.size))
		fail("file %d: another picture from single cells, status %d", number, status);
	join_close(&s);
	free(part);
	free(data);
}

/* Cells whose largest blocks have other sizes are ready at other times. Nobody sees that in the picture. */
static void
check_mixed(void)
{
	const Stream *const two = streams + count - 2;
	const HevcInfo *const i = &two->info;
	const int w = i->w - i->hidden[0] - i->hidden[1], h = i->h - i->hidden[2] - i->hidden[3];
	for (int bound = 0; bound <= 360; bound += 20) {
		AvifStill a[4];
		for (int n = 0; n < 4; n++) {
			const Kind k = { .picture = two + (n & 1), .other = two + (n >> 1), .kind = 1, .across = 3, .down = 2, .w = 3 * w, .h = 2 * h };
			File f = make_file(&k);
			const int status = read_file(a + n, &f, bound, bound, 0);
			if (status)
				fail("mixed grid %d, at most %d: status %d", n, bound, status);
			else if (a[0].width != a[n].width || a[0].height != a[n].height)
				fail("mixed grid %d, at most %d: another size", n, bound);
			else if (memcmp(a[0].pixels, a[n].pixels, (size_t) 4 * a[n].width * a[n].height))
				fail("mixed grid %d, at most %d: another picture", n, bound);
			free(f.data);
		}
		for (int n = 0; n < 4; n++)
			free(a[n].pixels);
	}
}

static Kind
some_kind(void)
{
	Kind k = { .picture = &streams[some(count)], .kind = some(4) };
	const HevcInfo *const i = &k.picture->info;
	const int w = i->w - i->hidden[0] - i->hidden[1], h = i->h - i->hidden[2] - i->hidden[3];
	k.across = 1 + some(3);
	k.down = 1 + some(3);
	k.w = w;
	k.h = h;
	if (k.kind == 1) {
		k.w = w * k.across - (some(2) ? some(w) : 0);
		k.h = h * k.down - (some(2) ? some(h) : 0);
	} else if (k.kind == 2) {
		k.w = 1 + some(300);
		k.h = 1 + some(300);
	}
	k.turned = some(3) ? 0 : some(4);
	k.mirrored = some(3) ? 0 : 1 + some(2);
	k.cut = !some(4);
	k.spread = some(2);
	if (k.picture >= streams + count - 2 && some(2))
		k.other = streams + count - 1 - (k.picture == streams + count - 1);
	/* A mask needs the same shape, or nearly. */
	if (!some(4))
		k.mask = &streams[some(count)];
	return k;
}

/* Each cell of a grid looks as it does alone, except for colors that it shares with its neighbours. */
static void
check_grid(int round)
{
	Kind k = { .picture = &streams[round % count], .across = 1 + some(3), .down = 1 + some(3) };
	const HevcInfo *const i = &k.picture->info;
	const int w = k.w = i->w - i->hidden[0] - i->hidden[1], h = k.h = i->h - i->hidden[2] - i->hidden[3];
	const int near_w = i->chroma == 1 || i->chroma == 2 ? 2 : 0, near_h = i->chroma == 1 ? 2 : 0;
	File one = make_file(&k);
	k.kind = 1;
	k.w *= k.across;
	k.h *= k.down;
	File all = make_file(&k);
	AvifStill a, b;
	const int first = read_file(&a, &one, 0, 0, 0), second = read_file(&b, &all, 0, 0, 0);
	if (first || second || a.width != w || a.height != h || b.width != k.w || b.height != k.h)
		fail("grid %d of stream %d: %d and %d, %d x %d and %d x %d", round, round % count, first, second, a.width, a.height, b.width, b.height);
	else
		for (int y = 0; y < k.h; y++)
			for (int x = 0; x < k.w; x++) {
				const int u = x % w, v = y % h;
				if (u < near_w || u >= w - near_w || v < near_h || v >= h - near_h)
					continue;
				if (memcmp(a.pixels + 4 * (v * w + u), b.pixels + 4 * (y * k.w + x), 4)) {
					fail("grid %d of stream %d: another pixel at %d, %d", round, round % count, x, y);
					y = k.h;
					break;
				}
			}
	free(a.pixels);
	free(b.pixels);
	free(one.data);
	free(all.data);
}

/* ---- Damage ---- */

static uint32_t
damage(uint8_t *data, uint32_t size)
{
	for (int i = 1 + some(4); i > 0 && size > 8; i--) {
		const uint32_t at = some(2) ? some(size) : some(size < 900 ? size : 900);
		switch (some(8)) {
		case 0:
			data[at] = some(256);
			break;
		case 1:
			data[at] += some(2) ? 1 : -1;
			break;
		case 2:
			if (at + 4 <= size)
				put_four(data + at, some(2) ? some(1 << 16) : 0xffffffff >> some(32));
			break;
		case 3:
			if (!some(4))
				size = at;
			break;
		case 4: {
			/* A part moves to another place. */
			const uint32_t to = some(size), n = some(40);
			if (at + n <= size && to + n <= size)
				memmove(data + to, data + at, n);
			break;
		}
		default:
			data[at] ^= 1 << some(8);
		}
	}
	return size;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 2000);
	for (uint32_t at = 0; at < sizeof(packed); at += 4 + four(packed + at))
		add_stream(packed + at + 4, four(packed + at));
	for (int i = 0; i < count; i++) {
		const int status = decode(&streams[i], i, streams[i].data, streams[i].size, 0, 1);
		if (status)
			fail("stream %d: status %d", i, status);
	}
	for (int i = 0; i < 20 * n; i++)
		check_bins();
	for (int i = 0; i < count; i++)
		check_grid(i);
	check_mixed();
	double slowest = 0;
	int pictures = 0, files = 0, whole = 0, read = 0;
	for (int i = 0; i < n; i++) {
		Stream s = streams[some(count)];
		uint8_t *const copy = memcpy(malloc(s.size), s.data, s.size);
		const uint32_t size = damage(copy, s.size);
		uint8_t *const data = memcpy(malloc(size), copy, size);
		const double start = now();
		pictures += !decode(&s, -1, data, size, some(2), 0);
		free(copy);
		free(data);
		const Kind k = some_kind();
		File f = make_file(&k);
		const int bounds[5] = { 0, 20, 64, 100, 360 }, bound = bounds[some(5)], good = i % 4 == 0;
		if (!good)
			f.size = damage(f.data, f.size);
		AvifStill still;
		/* A part with the shape of the bounds, or all of it */
		const int place = bound && some(2) ? 1 + some(65537) : 0, h = place ? 1 + some(360) : bound, status = read_file(&still, &f, bound, h, place);
		check_joined(&f, i, status, &still, bound, h, place);
		if (status && status != 409 && status != 413 && status != 415 && status != 422)
			fail("file %d: status %d", i, status);
		if (good) {
			whole++;
			read += !status;
		} else {
			files += !status;
		}
		const double took = now() - start;
		if (took > slowest)
			slowest = took;
		free(still.pixels);
		free(f.data);
	}
	printf("%d streams. %d of %d damaged ones still have pictures, and %d of %d damaged files. %d of %d other files are read. %d of all could come from several threads, %d of them from their first bytes on. The slowest one took %.0f ms.\n",
		count, pictures, n, files, n - whole, read, whole, joined, later, slowest);
	return finish();
}
