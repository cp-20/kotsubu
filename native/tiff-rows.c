#include "tiff-rows.h"
#include <stdlib.h>
#include <string.h>
#include "bytes.h"
#include "simd.h"

/* How much Deflate decompresses at a time */
enum { WINDOW = 65536 };

size_t
tiff_row_bytes(const Tiff *t)
{
	const size_t w = t->part_w, step = tiff_step(t);
	if (t->compression == TIFF_LOG || t->compression == TIFF_LOG24)
		return w * step;
	if (t->compression == TIFF_PIXAR)
		return 2 * w * step;
	if (t->across_y * t->down_y > 1)
		return (w + t->across_y - 1) / t->across_y * (t->across_y * t->down_y + 2);
	return (w * step * t->bits + 7) / 8;
}

int
tiff_part_rows(const Tiff *t, int y)
{
	const int left = t->h - y, rows = t->part_h < left ? t->part_h : left;
	return (rows + t->down_y - 1) / t->down_y;
}

static int
is_deflate(const Tiff *t)
{
	return t->compression == TIFF_DEFLATE || t->compression == TIFF_OLD_DEFLATE || t->compression == TIFF_PIXAR;
}

static int
fax_kind(const Tiff *t)
{
	switch (t->compression) {
	case TIFF_FAX_ROWS:
		return FAX_BYTES;
	case TIFF_FAX_WORDS:
		return FAX_WORDS;
	case TIFF_FAX3:
		return t->fax_options & 1 ? FAX_GROUP3_2D : FAX_GROUP3;
	case TIFF_FAX4:
		return FAX_GROUP4;
	default:
		return -1;
	}
}

int
tiff_part(const Tiff *t, uint32_t part, const uint8_t **in, size_t *size)
{
	if (part >= t->places.count)
		return 422;
	const uint32_t at = tiff_integer(t, &t->places, part);
	if (at >= t->size)
		return 422;
	const size_t most = t->size - at;
	uint32_t n = part < t->sizes.count ? tiff_integer(t, &t->sizes, part) : 0;
	const int alone = t->places.count == 1;
	/* The size can be missing, and a few programs write a wrong one. Then the data ends where
	 * that of the next part begins, if this is behind it. */
	if (!n && (alone || part >= t->sizes.count)) {
		const uint32_t next = part + 1 < t->places.count ? tiff_integer(t, &t->places, part + 1) : 0;
		n = next > at && next - at < most ? next - at : most;
	}
	if (!n || !at || (n > most && !alone && t->compression != TIFF_PLAIN))
		return 422;
	*in = t->file + at;
	*size = n < most && t->compression != TIFF_PLAIN ? n : most;
	return 0;
}

/* The most data that a part of this plane has */
static size_t
most_data(const Tiff *t, int plane)
{
	const uint32_t parts = (uint32_t) t->rows * t->columns;
	size_t most = 0;
	for (uint32_t i = plane * parts; i < (plane + 1) * parts; i++) {
		const uint8_t *in;
		size_t size;
		if (!tiff_part(t, i, &in, &size) && size > most)
			most = size;
	}
	return most;
}

int
tiff_rows_new(TiffRows *r, const Tiff *t, int plane, int most)
{
	*r = (TiffRows) { .t = t, .stride = tiff_row_bytes(t) };
	const size_t all = r->stride * tiff_part_rows(t, 0), taken = r->stride * most;
	int good = 1;
	if (t->reversed && t->compression != TIFF_JPEG && t->compression != TIFF_OLD_JPEG) {
		r->most_data = most_data(t, plane);
		/* Data without compression can go on up to the end of the file. */
		if (t->compression == TIFF_PLAIN && r->most_data > all)
			r->most_data = all;
		good = !!(r->turned = malloc(r->most_data + TIFF_SLACK));
	}
	if (t->compression == TIFF_LZW)
		return good && (r->lzw = tiff_lzw_new(all, taken)) ? 0 : 413;
	size_t room = taken;
	if (is_deflate(t)) {
		const size_t window = (taken > ZLIB_HISTORY ? taken : ZLIB_HISTORY) + WINDOW;
		r->end = room = all < window ? all : window;
	}
	/* The groups of bytes of a row */
	const int log = t->compression == TIFF_LOG || t->compression == TIFF_LOG24;
	if (log)
		room += 4 * (size_t) t->part_w;
	r->rows = malloc(room + ZLIB_SLACK + TIFF_SLACK);
	good &= !!r->rows;
	if (t->compression == TIFF_JPEG || t->compression == TIFF_OLD_JPEG)
		good &= !!(r->jpeg = tiff_jpeg_new(t));
	if (fax_kind(t) >= 0)
		good &= !!(r->fax = tiff_fax_new(fax_kind(t), t->part_w));
	if (log) {
		good &= !!(r->log = malloc(sizeof(TiffLog)));
		if (r->log)
			tiff_log_start(r->log, t->compression == TIFF_LOG24 ? LOG_COLORS24 : t->channels == 1 ? LOG_GRAY : LOG_COLORS);
	}
	return good ? 0 : 413;
}

void
tiff_rows_free(TiffRows *r)
{
	free(r->turned);
	free(r->rows);
	if (r->zlib)
		zlib_free(r->zlib);
	tiff_lzw_free(r->lzw);
	tiff_fax_free(r->fax);
	free(r->log);
	tiff_jpeg_free(r->jpeg);
}

/* The same bits from the other end */
static uint8_t
turned(unsigned v)
{
	v = (v & 0x55) << 1 | (v >> 1 & 0x55);
	v = (v & 0x33) << 2 | (v >> 2 & 0x33);
	return v << 4 | v >> 4;
}

int
tiff_rows_data(TiffRows *r, uint32_t part)
{
	const int status = tiff_part(r->t, part, &r->in, &r->size);
	if (status || !r->turned)
		return status;
	if (r->t->compression == TIFF_PLAIN && r->size > r->left)
		r->size = r->left;
	for (size_t i = 0; i < r->size; i++)
		r->turned[i] = turned(r->in[i]);
	r->in = r->turned;
	return 0;
}

int
tiff_rows_start(TiffRows *r, uint32_t part, int rows)
{
	const Tiff *const t = r->t;
	r->left = r->stride * rows;
	if (t->joined)
		return tiff_jpeg_start(r->jpeg, t->joined, t->joined_size, rows);
	const int status = tiff_rows_data(r, part);
	if (status)
		return status;
	if (r->jpeg)
		return tiff_jpeg_start(r->jpeg, r->in, r->size, rows);
	r->at = r->row = r->out = 0;
	r->repeat = r->literal = 0;
	if (r->lzw)
		tiff_lzw_start(r->lzw, r->in, r->size);
	if (r->fax)
		tiff_fax_start(r->fax, r->in, r->size);
	if (is_deflate(t)) {
		if (r->zlib)
			zlib_free(r->zlib);
		if (!(r->zlib = zlib_new()))
			return 413;
	}
	return 0;
}

/* ---- The kinds of compression ---- */

/* Rows without compression are in the file, except for the last ones: behind these,
 * there isn't enough that can be read. */
static const uint8_t *
plain_rows(TiffRows *r, size_t n)
{
	const uint8_t *const from = r->in + r->at;
	const size_t left = r->size - r->at;
	if (left < n)
		return NULL;
	r->at += n;
	return left - n >= TIFF_SLACK ? from : memcpy(r->rows, from, n);
}

static const uint8_t *
deflate_rows(TiffRows *r, size_t n)
{
	while (r->out - r->row < n) {
		if (r->out >= r->end) {
			/* Later matches can start so far back. */
			const size_t kept = r->out - r->row > ZLIB_HISTORY ? r->out - r->row : ZLIB_HISTORY, from = r->out - kept;
			memmove(r->rows, r->rows + from, kept);
			r->row -= from;
			r->out = kept;
		}
		const size_t last = r->row + r->left, stop = last < r->end ? last : r->end;
		const int result = zlib_read(r->zlib, r->in + r->at, r->size - r->at, r->rows, &r->out, stop);
		/* Some files have more data than the rows need, or a damaged end behind it. */
		if (result == ZLIB_MORE || (result != ZLIB_FULL && r->out - r->row < n))
			return NULL;
	}
	const uint8_t *const rows = r->rows + r->row;
	r->row += n;
	return rows;
}

static const uint8_t *
lzw_rows(TiffRows *r, size_t n)
{
	const uint8_t *const rows = tiff_lzw_read(r->lzw, &r->row, n);
	r->row += n;
	return rows;
}

/* Section 9 of TIFF 6.0. Some programs let runs go on in the next row. */
static const uint8_t *
packbits_rows(TiffRows *r, size_t n)
{
	size_t x = 0, at = r->at;
	int repeat = r->repeat, literal = r->literal;
	while (x < n) {
		if (!repeat && !literal) {
			if (r->size - at < 2)
				return NULL;
			const int code = (int8_t) r->in[at++];
			if (code >= 0)
				literal = code + 1;
			else if (code != -128)
				repeat = 1 - code;
			continue;
		}
		const size_t count = repeat + literal, some = count < n - x ? count : n - x;
		if (r->size - at < (repeat ? 1 : some))
			return NULL;
		/* Whole vectors, if they can be read. Codes have up to 128 bytes. */
		uint8_t *const out = r->rows + x;
		if (repeat) {
			const vec v = wasm_i8x16_splat(r->in[at]);
			for (size_t i = 0; i < some; i += 16)
				wasm_v128_store(out + i, v);
			repeat -= some;
			at += !repeat;
		}
		else {
			if (r->size - at >= some + 16)
				for (size_t i = 0; i < some; i += 16)
					wasm_v128_store(out + i, wasm_v128_load(r->in + at + i));
			else
				memcpy(out, r->in + at, some);
			literal -= some;
			at += some;
		}
		x += some;
	}
	r->at = at;
	r->repeat = repeat;
	r->literal = literal;
	return r->rows;
}

/* Scans of ThunderWare: gray with four bits. The first two bits of a byte say what the others are:
 * a run of the last pixel, differences of two or three bits, or a pixel. */
static int
thunder_row(TiffRows *r, uint8_t *out)
{
	enum { RUN, DIFFERENCES_2, DIFFERENCES_3, PIXEL };
	static const int8_t two[4] = { 0, 1, 0, -1 }, three[8] = { 0, 1, 2, 3, 0, -3, -2, -1 };
	const int w = r->t->part_w;
	int x = 0, last = 0;
	memset(out, 0, r->stride);
#define PUT(v) do { \
	last = (v) & 15; \
	if (x == w) \
		return 0; \
	out[x / 2] |= x % 2 ? last : last << 4; \
	x++; \
} while (0)
	while (x < w) {
		if (r->at == r->size)
			return 0;
		const int code = r->in[r->at++];
		switch (code >> 6) {
		case RUN:
			for (int i = code & 63; i; i--)
				PUT(last);
			break;
		case DIFFERENCES_2:
			for (int shift = 4; shift >= 0; shift -= 2) {
				const int v = code >> shift & 3;
				if (v != 2)
					PUT(last + two[v]);
			}
			break;
		case DIFFERENCES_3:
			for (int shift = 3; shift >= 0; shift -= 3) {
				const int v = code >> shift & 7;
				if (v != 4)
					PUT(last + three[v]);
			}
			break;
		case PIXEL:
			PUT(code);
		}
	}
#undef PUT
	return 1;
}

/* Pictures of NeXT computers: gray with two bits. 0 is a row without compression, and 64 one with
 * a part that isn't white. Other rows consist of runs. The last rows can be missing. */
static int
next_row(TiffRows *r, uint8_t *out)
{
	const uint8_t *const in = r->in + r->at;
	const size_t left = r->size - r->at;
	memset(out, 255, r->stride);
	if (!left)
		return 1;
	if (in[0] == 0) {
		if (left - 1 < r->stride)
			return 0;
		memcpy(out, in + 1, r->stride);
		r->at += 1 + r->stride;
		return 1;
	}
	if (in[0] == 64) {
		if (left < 5)
			return 0;
		const size_t start = big16(in + 1), n = big16(in + 3);
		if (start + n > r->stride || left - 5 < n)
			return 0;
		memcpy(out + start, in + 5, n);
		r->at += 5 + n;
		return 1;
	}
	const int w = r->t->part_w * tiff_step(r->t);
	size_t at = 0;
	for (int x = 0; x < w; at++) {
		if (at == left)
			return 0;
		for (int i = in[at] & 63; i && x < w; i--, x++)
			out[x / 4] ^= (3 - (in[at] >> 6)) << (6 - x % 4 * 2);
	}
	r->at += at;
	return 1;
}

static int
log_row(TiffRows *r, uint8_t *out)
{
	const int w = r->t->part_w;
	const size_t n = tiff_log_row(r->log, r->in + r->at, r->size - r->at, r->rows, out, w);
	r->at += n;
	return n > 0;
}

/* Those with a function for each row */
static const uint8_t *
single_rows(TiffRows *r, int n)
{
	const enum TiffCompression c = r->t->compression;
	uint8_t *const first = r->rows + (r->log ? 4 * (size_t) r->t->part_w : 0);
	for (int i = 0; i < n; i++) {
		uint8_t *const out = first + i * r->stride;
		if (!(r->jpeg ? tiff_jpeg_row(r->jpeg, out) : r->fax ? tiff_fax_row(r->fax, out) : r->log ? log_row(r, out) : c == TIFF_THUNDER ? thunder_row(r, out) : next_row(r, out)))
			return NULL;
	}
	return first;
}

const uint8_t *
tiff_rows_take(TiffRows *r, int n)
{
	const size_t bytes = n * r->stride;
	const uint8_t *rows;
	switch (r->t->compression) {
	case TIFF_PLAIN:
		rows = plain_rows(r, bytes);
		break;
	case TIFF_LZW:
		rows = lzw_rows(r, bytes);
		break;
	case TIFF_DEFLATE:
	case TIFF_OLD_DEFLATE:
	case TIFF_PIXAR:
		rows = deflate_rows(r, bytes);
		break;
	case TIFF_PACKBITS:
		rows = packbits_rows(r, bytes);
		break;
	default:
		rows = single_rows(r, n);
	}
	r->left -= bytes;
	return rows;
}
