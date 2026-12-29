/* resize.c against its kernels in floating point */
#include "../geometry.h"
#include "../resize.h"
#include "weights.h"

/* How transparent the pixels are. ENDS: only the rows at the ends of new ones have holes. */
enum Holes { OPAQUE, OPAQUE_AS_ALPHA, HOLES, ANY_ALPHA, ROWS_DIFFER, ENDS, HOLES_COUNT };
enum Colors { FLAT, SMOOTH, NOISE, STRIPES, SPARSE, COLORS_COUNT };

static uint32_t *
picture(int w, int h, int out_h, enum Holes holes, enum Colors colors)
{
	uint32_t *const p = malloc((size_t) w * h * 4);
	const uint32_t flat = some(1 << 24) | (holes == ANY_ALPHA ? 6 + some(250) : 255) << 24;
	/* Of so many rows, one differs from the row above it. */
	const int wide = 1 + some(3), rows = some(2), new = some(2) ? 1 : 2 + some(20);
	for (int y = 0; y < h; y++) {
		if (y && (colors == SPARSE || some(new))) {
			memcpy(p + y * w, p + (y - 1) * w, 4 * w);
			/* One changed sample can affect several groups of columns. */
			if (colors == SPARSE)
				p[y * w + some(w)] ^= holes == ANY_ALPHA ? 0xffffffff : 0xffffff;
			continue;
		}
		for (int x = 0; x < w; x++) {
			uint32_t *const out = p + y * w + x;
			if (colors == FLAT) {
				*out = flat;
				continue;
			}
			*out = colors == NOISE ? some(1 << 24) : colors == STRIPES ? (rows ? y : x) / wide % 2 ? 0xffffff : 0
				: (3 * x & 255) | (2 * y & 255) << 8 | ((x + y) & 255) << 16;
			const enum Holes here = holes == ROWS_DIFFER ? y / 5 % 4
				: holes == ENDS ? y * out_h / h != (y + 1) * out_h / h ? HOLES : OPAQUE : holes;
			if (here == HOLES)
				*out = some(2) ? *out | 0xff000000 : 0;
			else if (here == ANY_ALPHA)
				*out |= (some(3) ? some(3) ? some(256) : 255 : 0) << 24;
			else
				*out |= 0xff000000;
		}
	}
	return p;
}

/* Where a pixel of the unoriented result ends up */
static int
place(int orientation, int x, int y, int w, int h)
{
	const int left = w - 1 - x, up = h - 1 - y;
	switch (orientation) {
	case 2: return y * w + left;
	case 3: return up * w + left;
	case 4: return up * w + x;
	case 5: return x * h + y;
	case 6: return x * h + up;
	case 7: return left * h + up;
	case 8: return left * h + y;
	default: return y * w + x;
	}
}

/* The weights of an axis. The last source sample can be incomplete. */
static double *
axis(int from, int to, int pad, enum Kernel kernel, int block)
{
	double *const w = malloc((size_t) from * to * sizeof(double));
	const double step = (from - pad / 8.) / to;
	for (int i = 0; i < to; i++)
		if (has_lobes(kernel))
			block_weights(w + i * from, from, block, (i + 0.5) * step - 0.5, step, kernel_lobes(kernel));
		else
			area_weights(w + i * from, from, to, kernel == KERNEL_GRID, i);
	return w;
}

/* Colors are multiplied by alpha before they are mixed. Also write how much
 * rounding the weights may change this. */
static double *
exact(const uint32_t *src, int w, int h, int out_w, int out_h, int pad_x, int pad_y, enum Kernel kernel, double **rounding)
{
	const int a = usual_block(w, out_w), b = usual_block(h, out_h), large = a > 1 && b > 1;
	double *const x = axis(w, out_w, pad_x, kernel, large ? a : 1), *const y = axis(h, out_h, pad_y, kernel, large ? b : 1);
	double *const in = malloc((size_t) w * h * 4 * sizeof(double));
	for (int i = 0; i < w * h; i++) {
		in[4 * i + 3] = src[i] >> 24;
		for (int c = 0; c < 3; c++)
			in[4 * i + c] = in[4 * i + 3] * (src[i] >> 8 * c & 255);
	}
	double *const out = weigh(in, w, h, 4, x, out_w, y, out_h);
	/* The weights of two samples in each new row are exact. */
	*rounding = kernel == KERNEL_GRID && h > 2 * out_h ? calloc((size_t) out_w * out_h * 4, sizeof(double))
		: slack(in, w, h, 4, x, out_w, y, out_h, has_lobes(kernel));
	free(x);
	free(y);
	free(in);
	return out;
}

static Error errors[2];            /* opaque, or with alpha */

static void
check(int w, int h, int out_w, int out_h, int orientation, int pad_x, int pad_y, enum Kernel kernel, enum Colors colors)
{
	char name[200];
	const enum Holes holes = some(HOLES_COUNT);
	snprintf(name, sizeof(name), "%dx%d to %dx%d, orientation %d, padding %d %d, kernel %d, holes %d, colors %d",
		w, h, out_w, out_h, orientation, pad_x, pad_y, kernel, holes, colors);
	uint32_t *const src = picture(w, h, out_h, holes, colors);
	const size_t size = (size_t) out_w * out_h * 4;
	uint32_t *const out = malloc(size), *const again = malloc(size);
	Filter *const f = resize_new(w, h, out_w, out_h, orientation, holes != OPAQUE, pad_x, pad_y, kernel);
	if (!f) {
		fail("%s: refused", name);
		return;
	}
	/* The limits for memory in Rules.lean rely on this. */
	const int columns_most = f->strips ? f->strips->column_pairs : f->column_pairs, rows_most = f->strips ? f->strips->row_pairs : 0;
	if (columns_most > 3 * (w / out_w) + 4 || rows_most > 3 * (h / out_h) + 4)
		fail("%s: %d pairs of columns and %d of rows", name, columns_most, rows_most);
	/* Rows arrive in groups of any size, with nothing behind the last one. The same row can arrive many
	 * times at once. */
	const int most = some(3) ? 9 : 60;
	for (int y = 0, n; y < h; y += n) {
		int same = 1;
		while (y + same < h && !memcmp(src + y * w, src + (y + same) * w, 4 * w))
			same++;
		const int again = same > 1 ? some(4) : !some(4);
		n = again ? 1 + some(same) : smaller(1 + some(most), h - y);
		const int stride = again ? 0 : w + (some(3) ? 0 : some(9));
		uint32_t *const rows = malloc(4 * (stride * (n - 1) + w));
		for (int i = 0; i < n; i++)
			memcpy(rows + i * stride, src + (y + i) * w, 4 * w);
		resize_rows(f, (uint8_t *) rows, 4 * stride, n, (uint8_t *) out);
		free(rows);
	}
	/* The filter can be used again. */
	for (int i = 0; i < 2; i++) {
		memset(again, 77, size);
		resize_frame(f, (const uint8_t *) src, (uint8_t *) again);
		if (memcmp(again, out, size))
			fail("%s: a whole frame differs from its rows", name);
	}
	/* An update writes the same, and tells which part was different. */
	int left = 1 << 30, top = left, right = -1, bottom = -1;
	const int columns = orientation >= 5 ? out_h : out_w;
	for (int n = some(4); n > 0; n--) {
		const int i = some(out_w * out_h), x = i % columns, y = i / columns;
		again[i] = ~out[i];
		left = smaller(left, x);
		top = smaller(top, y);
		right = larger(right, x);
		bottom = larger(bottom, y);
	}
	const Rect changed = resize_update(f, (const uint8_t *) src, (Rect) { 0, 0, w, h }, (uint8_t *) again);
	if (memcmp(again, out, size))
		fail("%s: an update differs", name);
	if (right < 0 ? !rect_empty(changed) : changed.x != left || changed.y != top ||
			changed.x + changed.w != right + 1 || changed.y + changed.h != bottom + 1)
		fail("%s: %d,%d %dx%d changed, not %d,%d to %d,%d", name, changed.x, changed.y, changed.w, changed.h,
			left, top, right, bottom);
	/* Restore a rectangle of the source: rows, columns, a few pixels, or any other. The new averages
	 * can need its neighbours. */
	for (int i = 0; i < 4; i++) {
		Rect r = { some(w), some(h), 1, 1 };
		if (i == 0)
			r = (Rect) { 0, r.y, w, 1 };
		else if (i == 1)
			r = (Rect) { r.x, 0, 1, h };
		else if (i == 2)
			r.w += some(w - r.x), r.h += some(h - r.y);
		for (int n = 0; n < 2; n++) {
			for (int y = r.y; y < r.y + r.h; y++)
				for (int x = r.x; x < r.x + r.w; x++)
					src[y * w + x] ^= 0xffffff;
			if (!n)
				resize_frame(f, (const uint8_t *) src, (uint8_t *) again);
		}
		resize_update(f, (const uint8_t *) src, r, (uint8_t *) again);
		if (memcmp(again, out, size))
			fail("%s: replacing %dx%d pixels at %d,%d changed the result", name, r.w, r.h, r.x, r.y);
		/* It uses all columns again. */
		memset(again, 77, size);
		resize_frame(f, (const uint8_t *) src, (uint8_t *) again);
		if (memcmp(again, out, size))
			fail("%s: a whole frame differs after an update of %dx%d pixels at %d,%d", name, r.w, r.h, r.x, r.y);
	}
	resize_free(f);

	/* An average of very many rows is replaced. */
	if (kernel == KERNEL_AREA && h > 64 * out_h)
		kernel = KERNEL_LANCZOS;
	double *rounding, *const want = exact(src, w, h, out_w, out_h, pad_x, pad_y, kernel, &rounding);
	const int same = w == out_w && h == out_h && !pad_x && !pad_y;
	const int block = usual_block(w, out_w) > 1 ? usual_block(h, out_h) : 1;
	for (int y = 0; y < out_h; y++)
		for (int x = 0; x < out_w; x++) {
			const uint32_t p = out[place(orientation, x, y, out_w, out_h)];
			const double *const e = want + 4 * (y * out_w + x), *const r = rounding + 4 * (y * out_w + x);
			const double alpha = fmin(fmax(e[3], 0), 255);
			/* Adding up translucent rows rounds each product. For Lanczos, colors that are multiplied by alpha, and
			 * alpha itself, have 14 bits between both steps, so each is wrong by at most 1 / 128. Each row of a
			 * block rounds them, too, by at most half as much. */
			const double more = holes == OPAQUE ? 0 : has_lobes(kernel) ? (block > 1 ? 2 + block : 2) / 128. : 0.51;
			/* That can change a picture with one color, too, if it is almost transparent. */
			const int exactly = colors == FLAT && *src >> 24 == 255;
			if (exactly ? p != *src : !(p >> 24) && p && !same)
				fail("%s: %08x at %d,%d", name, p, x, y);
			for (int c = 0; c < 4; c++) {
				if (c < 3 && !(p >> 24))
					continue;
				const double value = c == 3 ? alpha : fmin(fmax(e[c] / e[3], 0), 255), weight = c == 3 ? 1 : alpha / 255;
				const double most = 0.52 * weight + more + (c == 3 ? r[3] : r[c] / 255 + 2 * r[3]);
				if (add_error(&errors[holes != OPAQUE], weight * ((p >> 8 * c & 255) - value)) > most)
					fail("%s: channel %d is %d at %d,%d, not %.2f (up to %.2f)", name, c, p >> 8 * c & 255, x, y, value, most);
			}
		}
	free(want);
	free(rounding);
	free(src);
	free(out);
	free(again);
}

/* A large reduction with blocks: a picture that looks the same from the other sides stays so, and the finest
 * stripes nearly become what Lanczos makes from single pixels. */
static void
check_blocks(int out_w, int out_h)
{
	const int w = 4 * out_w + some(1 + 16 * out_w), h = 4 * out_h + some(1 + 16 * out_h);
	uint32_t *const src = malloc(4 * w * h), *const out = malloc(4 * out_w * out_h);
	Filter *const f = resize_new(w, h, out_w, out_h, 1, 0, 0, 0, KERNEL_LANCZOS);
	if (!f) {
		fail("%dx%d to %dx%d: refused", w, h, out_w, out_h);
		return;
	}
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const uint32_t *const other = y > h - 1 - y ? src + (h - 1 - y) * w + x : x > w - 1 - x ? src + y * w + w - 1 - x : NULL;
			src[y * w + x] = other ? *other : 0xff000000 | (some(2) ? 0xffffff : 0);
		}
	resize_frame(f, (const uint8_t *) src, (uint8_t *) out);
	for (int y = 0; y < out_h; y++)
		for (int x = 0; x < out_w; x++) {
			const int here = out[y * out_w + x] & 255, across = out[y * out_w + out_w - 1 - x] & 255, down = out[(out_h - 1 - y) * out_w + x] & 255;
			if (abs(here - across) > 1 || abs(here - down) > 1)
				fail("%dx%d to %dx%d: %d at %d,%d of a symmetric picture, but %d and %d on the other sides", w, h, out_w, out_h, here, x, y, across, down);
		}
	for (int down = 0; down < 2; down++) {
		const int from = down ? h : w, to = down ? out_h : out_w;
		double *const weights = axis(from, to, 0, KERNEL_LANCZOS, 1);
		for (int i = 0; i < w * h; i++)
			src[i] = (down ? i / w : i % w) % 2 ? 0xff000000 : 0xffffffff;
		resize_frame(f, (const uint8_t *) src, (uint8_t *) out);
		for (int i = 0; i < out_w * out_h; i++) {
			const int at = down ? i / out_w : i % out_w, level = out[i] & 255;
			double want = 0;
			for (int j = 0; j < from; j += 2)
				want += 255 * weights[at * from + j];
			if (fabs(level - want) > (at == 0 || at == to - 1 ? 14 : 4))
				fail("%dx%d to %dx%d: %s stripes are %d at %d, not %.1f", w, h, out_w, out_h, down ? "horizontal" : "vertical", level, at, want);
		}
		free(weights);
	}
	resize_free(f);
	free(src);
	free(out);
}

/* Whether any pixel is translucent decides how a new row is divided, also in columns where all are opaque. That rounds
 * a few pixels in a million differently. So an update of only these columns has to know about the other ones. */
static void
check_translucent_column(int clear)
{
	const int w = 600 + some(400), h = 600 + some(400), out_w = w / (3 + some(3)) - some(20), out_h = h / (3 + some(3)) - some(20);
	const size_t size = (size_t) out_w * out_h * 4;
	uint32_t *const src = picture(w, h, out_h, OPAQUE, NOISE), *const want = malloc(size), *const out = malloc(size);
	Filter *const f = resize_new(w, h, out_w, out_h, 1, 1, 0, 0, KERNEL_AREA);
	for (int y = 0; clear && y < h; y++)
		src[y * w + w - 1] ^= 0x80000000;
	resize_frame(f, (const uint8_t *) src, (uint8_t *) want);
	for (int all = 0; all < 2; all++) {
		/* Everything was changed in between, either in all columns or in all but the last ones. */
		const int columns = all ? w : w - 20;
		memcpy(out, want, size);
		for (int y = 0; y < out_h; y++)
			memset(out + y * out_w, 77, 4 * (columns * out_w / w));
		resize_update(f, (const uint8_t *) src, (Rect) { 0, 0, columns, h }, (uint8_t *) out);
		if (memcmp(out, want, size))
			fail("%dx%d to %dx%d: updating %d columns differs%s", w, h, out_w, out_h, columns, clear ? ", with a translucent one" : "");
	}
	resize_free(f);
	free(src);
	free(want);
	free(out);
}

/* Opaque white pixels next to translucent ones. Each row can add 1 too much to alpha, and nothing is clipped.
 * With many rows for a new one, their weights are the smallest. */
static void
check_opaque_beside(int h, int out_h, enum Kernel kernel)
{
	enum { W = 8, OUT_W = 2 };
	uint32_t *const src = malloc(4 * W * h), *const out = malloc(4 * OUT_W * out_h);
	for (int i = 0; i < W * h; i++)
		src[i] = i % W < W / 2 ? 0xffffffff : 0x80ffffff;
	Filter *const f = resize_new(W, h, OUT_W, out_h, 1, 1, 0, 0, kernel);
	resize_frame(f, (const uint8_t *) src, (uint8_t *) out);
	for (int y = 0; y < out_h; y++)
		if (out[OUT_W * y] != 0xffffffff)
			fail("%d rows to %d: opaque white is %08x in row %d", h, out_h, out[OUT_W * y], y);
	resize_free(f);
	free(src);
	free(out);
}

/* Feed all rows, in groups of any size, or each one alone, as those of an interlaced picture. */
static void
feed(Filter *f, const uint32_t *src, int w, int h, uint32_t *out)
{
	const int alone = !some(3);
	for (int y = 0, n; y < h; y += n) {
		int same = 1;
		while (!alone && y + same < h && !memcmp(src + y * w, src + (y + same) * w, 4 * w))
			same++;
		n = alone ? 1 : same > 1 ? 1 + some(same) : smaller(1 + some(some(2) ? 6 : 60), h - y);
		resize_rows(f, (const uint8_t *) (src + y * w), same > 1 || alone ? 0 : 4 * w, n, (uint8_t *) out);
	}
}

/* Rows which are like the one above them, but for a few pixels: using columns of the new rows again changes nothing.
 * Returns how many of the new rows had such columns. */
static int
check_repeats(void)
{
	enum { KINDS = 5 };
	/* Weights are only rounded if there are more than 254 rows. */
	const int w = 64 + some(400), h = 20 + some(some(4) ? 150 : 700), out_w = 1 + some(w), out_h = larger(1, h / (1 + some(4)) - some(6));
	const int holes = some(3), rare = 1 + some(12), orientation = 1 + some(8);
	const uint32_t alpha[KINDS] = { 255, 255, 255, holes ? 0 : 255, holes == 2 ? 128 : 255 };
	const size_t size = (size_t) out_w * out_h * 4;
	uint32_t *const src = malloc(4 * w * h), *const want = malloc(size), *const out = malloc(size);
	for (int x = 0; x < w; x++)
		src[x] = 0xff000000 | some(1 << 24);
	for (int y = 1; y < h; y++) {
		/* Some are like an earlier row again. */
		memcpy(src + y * w, src + (some(4) ? y - 1 : larger(0, y - 2 - some(5))) * w, 4 * w);
		/* Some rows are completely different, and some parts have many different ones. */
		for (int n = some(rare) ? 0 : some(8) ? 1 + some(4) : w; n > 0; n--)
			src[y * w + some(w)] = alpha[y > h / 2 ? some(KINDS) : 0] << 24 | some(1 << 24);
		for (int x = 0; h / 3 < y && y < h / 2 && x < 10; x++)
			src[y * w + w - 1 - x] ^= some(1 << 24);
	}
	Filter *const usual = resize_new(w, h, out_w, out_h, orientation, holes > 0, 0, 0, KERNEL_AREA);
	Filter *const f = resize_new(w, h, out_w, out_h, orientation, holes > 0, 0, 0, KERNEL_AREA);
	if (!resize_repeats(f))
		fail("no memory");
	resize_frame(usual, (const uint8_t *) src, (uint8_t *) want);
	const int used = f->repeats != NULL;
	/* The memory can have any row of a picture before, also one that comes again here. */
	int first = 1;
	while (first < h - 1 && !memcmp(src, src + first * w, 4 * w))
		first++;
	if (used)
		memcpy(f->repeats->last, src + first * w, 4 * w);
	for (int again = 0; again < 3; again++) {
		memset(out, 77, size);
		if (!again)
			feed(f, src, w, h, out);
		else
			resize_frame(f, (const uint8_t *) src, (uint8_t *) out);
		if (memcmp(out, want, size))
			fail("%dx%d to %dx%d, holes %d, 1 / %d of the rows: using columns again changes the result", w, h, out_w, out_h, holes, rare);
	}
	resize_free(usual);
	resize_free(f);
	free(src);
	free(want);
	free(out);
	return used;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 1500);
	for (int out_h = 1; out_h <= 40; out_h++)
		for (int rows = 1; rows <= 64; rows++)
			for (int grid = 0; grid < 2; grid++)
				check_opaque_beside(rows * out_h - (rows > 1 ? some(out_h) : 0), out_h, grid ? KERNEL_GRID : KERNEL_AREA);
	for (int i = 0; i < 20; i++)
		check_translucent_column(i % 4 != 0);
	int used = 0;
	for (int i = 0; i < n; i++)
		used += check_repeats();
	if (used < n / 2)
		fail("only %d of %d filters use columns again", used, n);
	check(211, 35, 81, 15, 1, 0, 0, KERNEL_LANCZOS, SPARSE);
	check(421, 70, 65, 9, 1, 0, 0, KERNEL_LANCZOS, SPARSE);
	for (int i = 0; i < n / 4; i++)
		check_blocks(1 + some(20), 1 + some(20));
	for (int i = 0; i < n; i++) {
		const int most = i % 50 ? 60 : 300;
		int w = 1 + some(most), h = 1 + some(most), out_w = 1 + some(w), out_h = 1 + some(h), pad_x = 0, pad_y = 0;
		const enum Kernel kernel = some(4);
		const int many = i % 8 == 1;
		if (many) {
			/* Many rows for each new one. Those at its ends can have no weight, whatever they are. */
			w = 1 + some(12);
			h = 1 + some(6000);
			out_w = 1 + some(w);
			out_h = smaller(1 + some(40), h);
		}
		switch (many ? 5 : some(5)) {
		case 0:
			/* Halves have kernels of their own. */
			w = 2 * out_w;
			h = 2 * out_h;
			break;
		case 1:
			w = out_w * (1 + some(7));
			h = out_h * (1 + some(7));
			break;
		case 2:
		case 3:
			out_h = usual_height(w, h, out_w);
		}
		if (has_lobes(kernel) && !some(3)) {
			pad_x = some(8);
			pad_y = some(8);
		}
		check(w, h, out_w, out_h, some(2) ? 1 : 1 + some(8), pad_x, pad_y, kernel, some(COLORS_COUNT));
	}
	printf("resize: %d pictures, errors up to %.2f (%.3f on average), and %.2f (%.3f) with alpha\n", n,
		errors[0].most, root_mean_square(&errors[0]), errors[1].most, root_mean_square(&errors[1]));
	return finish();
}
