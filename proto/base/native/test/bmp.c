/* The reader of bitmaps, with files of all kinds from a writer that knows the
 * color of each pixel */
#include "../bmp.h"
#include "check.h"

enum { SIDE = 70 };
static uint8_t data[1 << 17];
static size_t length;
static uint32_t colors[SIDE * SIDE];     /* from the top, in BGRA */
static int w, h;

static void
add(uint32_t v, int bytes)
{
	for (int i = 0; i < bytes; i++)
		data[length++] = i < 4 ? v >> 8 * i : 0;
}

static void
put32(size_t at, uint32_t v)
{
	for (int i = 0; i < 4; i++)
		data[at + i] = v >> 8 * i;
}

/* Pixels which are indexes in runs */
static void
write_runs(const uint8_t *indexes, int four, int rows)
{
	/* Skipped pixels are black. */
	int partial = rows < h;
	for (int y = 0; y < rows; y++) {
		const uint8_t *const row = indexes + (h - 1 - y) * w;
		uint32_t *const color = colors + (h - 1 - y) * w;
		int x = 0;
		while (x < w) {
			const int left = w - x, how = some(8);
			if (how == 0) {
				/* The rest of the row, or a part of it */
				const int skip = some(3) ? (int) some(left + 1) : left;
				for (int i = 0; i < skip; i++)
					color[x + i] = 0xff000000;
				x += skip;
				if (skip == left && some(2)) {
					partial |= y == h - 1;
					break;
				}
				add(0, 1);
				add(2, 1);
				add(skip, 1);
				add(0, 1);
			} else if (how < 4 && left > 2) {
				const int n = 3 + some(smaller(left, 255) - 2);
				add(0, 1);
				add(n, 1);
				const size_t start = length;
				for (int i = 0; i < n; i += 1 + four)
					add(four ? row[x + i] << 4 | (i + 1 < n ? row[x + i + 1] : some(16)) : row[x + i], 1);
				if ((length - start) & 1)
					add(some(256), 1);
				x += n;
			} else {
				/* As long as one color, or two in turn, are the same */
				const int a = row[x], b = four && left > 1 ? row[x + 1] : a;
				int n = 1;
				while (n < left && n < 255 && row[x + n] == (n & 1 ? b : a))
					n++;
				n = 1 + some(n);
				/* What is behind the end of a row doesn't matter. */
				const int more = n == left && !some(4) ? some(256 - n) : 0;
				add(n + more, 1);
				add(four ? a << 4 | b : a, 1);
				x += n;
			}
		}
		if (y < h - 1 || some(3))
			add(0, 2);
	}
	/* The end only has to be marked if there are pixels left. */
	if (partial || some(4))
		add(0x100, 2);
	for (int i = 0; i < (h - rows) * w; i++)
		colors[i] = 0xff000000;
}

static uint32_t
scaled(uint32_t v, int bits)
{
	return (uint32_t) floor(v * 255. / ((1u << bits) - 1) + 0.5);
}

/* Returns whether the pixels have transparency. */
static void
write_bitmap(void)
{
	static const int sizes[] = { 12, 40, 52, 56, 108, 124 }, depths[] = { 1, 4, 8, 16, 24, 32 };
	const int size = sizes[some(6)], old = size == 12;
	int depth = depths[some(6)];
	if (old && (depth == 16 || depth == 32))
		depth = 24;
	const int runs = !old && (depth == 4 || depth == 8) && some(2), up = old || runs || some(2);
	const int masks = (depth == 16 || depth == 32) && some(3) ? size == 40 && some(2) ? 6 : 3 : 0;
	const int packing = runs ? depth == 8 ? 1 : 2 : masks;
	/* Without a number in the header, a table that isn't complete ends where the
	 * pixels start. */
	const int count = depth > 8 ? 0 : some(3) ? 1 + (int) some(1 << depth) : 1 << depth, said = !old && some(2);
	w = 1 + some(SIDE);
	h = 1 + some(SIDE);
	length = 0;
	add(0x4d42, 2);
	add(0, 12);
	add(size, 4);
	if (old) {
		add(w, 2);
		add(h, 2);
		add(1, 2);
		add(depth, 2);
	} else {
		add(w, 4);
		add(up ? h : -h, 4);
		add(1, 2);
		add(depth, 2);
		add(packing, 4);
		add(some(3) ? 0 : some(100000), 4);
		add(some(5000), 4);
		add(some(5000), 4);
		add(said ? count : 0, 4);
		add(0, 4);
	}
	/* Red, green, blue and alpha. The sums of all bits fit into the pixel. */
	int bits[4] = { 5, 5, 5, 0 }, shift[4] = { 10, 5, 0, 0 };
	if (depth == 32)
		for (int i = 0; i < 3; i++) {
			bits[i] = 8;
			shift[i] = 16 - 8 * i;
		}
	if (masks) {
		const int four = masks == 6 || size > 52;
		int left = depth, order[4] = { 0, 1, 2, 3 };
		for (int i = 0; i < 4; i++) {
			const int k = i + some(4 - i), t = order[i];
			order[i] = order[k];
			order[k] = t;
		}
		bits[3] = shift[3] = 0;
		for (int i = 0; i < 4; i++) {
			/* Each part leaves a bit for those that follow. */
			const int c = order[i], most = smaller(left - (3 - i), some(9) ? 12 : 32);
			if (c == 3 && (!four || !some(3)))
				continue;
			const int gap = some(3) ? 0 : some(left - (3 - i) > 1 ? 2 : 1);
			bits[c] = 1 + some(most - gap);
			left -= gap + bits[c];
			shift[c] = left;
		}
		if (depth == 32 && !some(4))
			/* Bytes in any order */
			for (int i = 0; i < 4; i++) {
				bits[i] = i < 3 || bits[3] ? 8 : 0;
				shift[i] = 8 * order[i];
			}
		uint32_t fields[4];
		for (int i = 0; i < 4; i++) {
			fields[i] = ((1u << bits[i]) - 1) << shift[i];
			/* These bits don't exist. */
			if (depth == 16 && !some(3))
				fields[i] |= some(2) ? 0xff000000 : some(1 << 16) << 16;
		}
		for (int i = 0; i < (size > 40 ? 3 + (size > 52) : 3 + (masks == 6)); i++)
			add(fields[i], 4);
	}
	while (length < 14 + (size_t) size)
		add(0, 1);
	uint32_t table[256];
	for (int i = 0; i < 256; i++)
		table[i] = 0xff000000 | (i < count ? some(1 << 24) : 0);
	for (int i = 0; i < count; i++) {
		add(table[i] & 0xffffff, 3);
		if (!old)
			add(some(256), 1);
	}
	if (depth > 8 || said || count == 1 << depth)
		for (int i = some(3) ? 0 : some(40); i; i--)
			add(some(256), 1);
	put32(10, length);

	if (runs) {
		static uint8_t indexes[SIDE * SIDE];
		for (int i = 0; i < w * h; i++) {
			indexes[i] = i && some(4) ? indexes[i - 1 - (i > 1 && some(2))] : some(1 << depth);
			colors[i] = table[indexes[i]];
		}
		write_runs(indexes, depth == 4, some(5) ? h : (int) some(h + 1));
		return;
	}
	for (int y = 0; y < h; y++) {
		uint32_t *const row = colors + (up ? h - 1 - y : y) * w;
		uint64_t gathered = 0;
		int held = 0;
		for (int x = 0; x < w; x++) {
			if (depth <= 8) {
				const int v = some(1 << depth);
				row[x] = table[v];
				gathered = gathered << depth | v;
				held += depth;
				if (held == 8 || x == w - 1) {
					add(gathered << (8 - held), 1);
					gathered = held = 0;
				}
			} else if (depth == 24) {
				const uint32_t v = some(1 << 24);
				row[x] = 0xff000000 | v;
				add(v, 3);
			} else {
				uint32_t v = 0, all = 0, pixel = 0;
				for (int i = 0; i < 4; i++) {
					const uint32_t part = bits[i] ? some(1u << bits[i]) : 0;
					v |= part << shift[i];
					all |= ((1u << bits[i]) - 1) << shift[i];
					const uint32_t level = bits[i] ? scaled(part, bits[i]) : 255;
					pixel |= level << (i == 3 ? 24 : 16 - 8 * i);
				}
				row[x] = pixel;
				add(v | (some(1u << 31) & ~all), depth / 8);
			}
		}
		while (y < h - 1 && (length - (data[10] | data[11] << 8 | data[12] << 16)) & 3)
			add(some(256), 1);
	}
}

/* Copies without anything behind them */
static int
read_exact(size_t n, uint32_t **pixels, Bitmap *b)
{
	uint8_t *const copy = malloc(n);
	memcpy(copy, data, n);
	*pixels = NULL;
	int status = read_bitmap(b, copy, n);
	if (!status) {
		*pixels = malloc(sizeof(uint32_t) * b->w * b->h);
		status = read_bitmap_pixels(b, copy, n, *pixels);
	}
	free(copy);
	return status;
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 20000);
	for (int i = 0; i < count && failures < 10; i++) {
		write_bitmap();
		Bitmap b;
		uint32_t *pixels;
		const int status = read_exact(length, &pixels, &b);
		if (status)
			fail("%d: status %d, %d x %d, depth %d", i, status, w, h, data[data[14] == 12 ? 24 : 28]);
		else if (b.w != w || b.h != h)
			fail("%d: %d x %d instead of %d x %d", i, b.w, b.h, w, h);
		else
			for (int k = 0; k < w * h; k++)
				if (pixels[k] != colors[k]) {
					fail("%d: pixel %d, %d of %d x %d: %08x instead of %08x, depth %d", i, k % w, k / w, w, h, pixels[k], colors[k], b.depth);
					break;
				}
		free(pixels);
		/* Damage must not lead to a wrong access. Some files are still fine. */
		for (int k = 1 + some(4); k; k--)
			data[some(3) ? some(smaller(length, 70)) : some(length)] = some(4) ? some(256) : 255 * some(2);
		read_exact(some(2) ? length : 1 + some(length), &pixels, &b);
		free(pixels);
	}
	/* Only what no other program writes any more */
	static const struct {
		int at;
		uint32_t v;
		int status;
	} others[] = { { 14, 64, 415 }, { 14, 16, 415 }, { 14, 41, 415 }, { 14, 65, 422 }, { 14, 11, 422 }, { 30, 4, 415 }, { 30, 5, 415 }, { 30, 7, 415 }, { 28, 2, 415 }, { 28, 5, 422 }, { 18, 8193, 413 },
		{ 22, 8193, 413 }, { 22, 0x80000000, 413 }, { 18, 0, 422 }, { 22, 0, 422 }, { 18, 0xffffffff, 422 } };
	for (size_t i = 0; i < sizeof(others) / sizeof(others[0]); i++) {
		do
			write_bitmap();
		while (data[14] != 40 || data[28] != 24);
		put32(others[i].at, others[i].v);
		Bitmap b;
		uint32_t *pixels;
		const int status = read_exact(length, &pixels, &b);
		if (status != others[i].status)
			fail("%u at %d: status %d", others[i].v, others[i].at, status);
		free(pixels);
	}
	return finish();
}
