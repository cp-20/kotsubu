/* Decode two consecutive Paeth rows together, traversing one diagonal
 * at a time. The first pixel is one column ahead of the second, so its
 * previous result is already the other pixel's upper neighbour.
 */
#include <wasm_simd128.h>

static inline v128_t
paeth(v128_t left, v128_t up, v128_t corner)
{
	/* The standard distance test selects the nearer endpoint outside
	 * the middle third of [lo,hi], and the corner inside it. At either
	 * boundary the original tie-break favours the endpoint.
	 */
	const v128_t lo = wasm_i16x8_min(left, up);
	const v128_t hi = wasm_i16x8_max(left, up);
	const v128_t t = wasm_i16x8_sub(wasm_i16x8_mul(corner, wasm_i16x8_splat(3)),
		wasm_i16x8_add(left, up));
	return wasm_v128_bitselect(lo, wasm_v128_bitselect(hi, corner, wasm_i16x8_le(t, lo)),
		wasm_i16x8_ge(t, hi));
}

/* Loads can include one byte of the following pixel or filter tag.
 * Neither the extra RGB lane nor the four bytes of read-ahead in the
 * epilogue are copied to an output pixel. The staging area is padded.
 */
static inline void
paeth_rows(uint8_t *row, int stride, int width, int channels)
{
	v128_t corner = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(row - stride));
	v128_t left = wasm_i8x16_add(corner,
		wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(row)));

	for (int x = 0; x < width; x++) {
		uint8_t *p = row + x * channels;
		uint8_t *q = p + stride;
		v128_t above = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(p + channels - stride));
		v128_t up = wasm_i32x4_shuffle(above, left, 0, 1, 4, 5);
		v128_t delta = wasm_v128_load32_lane(q, wasm_v128_load32_zero(p + channels), 1);
		v128_t value = wasm_i8x16_add(wasm_u16x8_extend_low_u8x16(delta),
			paeth(left, up, corner));
		/* Store row 0 at x and row 1 at x, discarding the unused
		 * first-row prediction past the right edge. */
		v128_t bytes = wasm_u8x16_narrow_i16x8(left, value);
		if (channels == 4) {
			wasm_v128_store32_lane(p, bytes, 0);
			wasm_v128_store32_lane(q, bytes, 3);
		}
		else {
			wasm_v128_store16_lane(p, bytes, 0);
			wasm_v128_store8_lane(p + 2, bytes, 2);
			wasm_v128_store16_lane(q, bytes, 6);
			wasm_v128_store8_lane(q + 2, bytes, 14);
		}
		left = value;
		corner = up;
	}
}

static inline void
paeth_pair(uint8_t *row, int stride, int width, int channels)
{
	if (channels == 3)
		paeth_rows(row, stride, width, 3);
	else
		paeth_rows(row, stride, width, 4);
}

/* Decode one RGB(A) row. For Average and Paeth each color evolves
 * independently, with one pixel of state from the current and prior row.
 * Those rows have the same 16-byte read padding as paeth_rows().
 */
static inline void
predict_row(uint8_t *row, const uint8_t *prev, int w, int channels, int filter)
{
	v128_t left = wasm_i16x8_splat(0);
	v128_t corner = left;
	for (int x = 0; x < w; x++) {
		uint8_t *p = row + x * channels;
		v128_t up = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(prev + x * channels));
		v128_t delta = wasm_u16x8_extend_low_u8x16(wasm_v128_load32_zero(p));
		v128_t pred = filter == 4 ? paeth(left, up, corner) : wasm_u16x8_shr(wasm_i16x8_add(left, up), 1);
		left = wasm_i8x16_add(delta, pred);
		corner = up;
		v128_t value = wasm_u8x16_narrow_i16x8(left, left);
		if (channels == 4)
			wasm_v128_store32_lane(p, value, 0);
		else {
			wasm_v128_store16_lane(p, value, 0);
			wasm_v128_store8_lane(p + 2, value, 2);
		}
	}
}

/* Four pixels of Sub form a parallel prefix sum modulo 256. Carry
 * only the final pixel across vectors. */
static inline void
sub_row(uint8_t *p, int w, int c)
{
	const v128_t z = wasm_i8x16_splat(0);
	v128_t carry = z;
	int i = 0;
	for (; i + 4 <= w; i += 4) {
		v128_t delta = wasm_v128_load(p + c * i);
		v128_t s = wasm_i8x16_add(delta, carry);
		if (c == 4) {
			s = wasm_i8x16_add(s, wasm_i32x4_shuffle(z, s, 0, 4, 5, 6));
			s = wasm_i8x16_add(s, wasm_i32x4_shuffle(z, s, 0, 0, 4, 5));
			carry = wasm_i32x4_shuffle(s, z, 3, 4, 4, 4);
			wasm_v128_store(p + c * i, s);
		}
		else {
			s = wasm_i8x16_add(s, wasm_i8x16_shuffle(z, s, 0, 0, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28));
			s = wasm_i8x16_add(s, wasm_i8x16_shuffle(z, s, 0, 0, 0, 0, 0, 0, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25));
			carry = wasm_i8x16_shuffle(s, z,
				9, 10, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16);
			wasm_v128_store64_lane(p + c * i, s, 0);
			wasm_v128_store32_lane(p + c * i + 8, s, 2);
		}
	}
	for (int j = i ? c * i : c; j < w * c; ++j)
		p[j] += p[j - c];
}

static inline void
filter_row(uint8_t *p, int stride, int width, int c, int filter)
{
	if (filter == 1) {
		if (c == 4)
			sub_row(p, width, 4);
		else
			sub_row(p, width, 3);
	}
	else if (filter == 3) {
		if (c == 4)
			predict_row(p, p - stride, width, 4, 3);
		else
			predict_row(p, p - stride, width, 3, 3);
	}
	else {
		if (c == 4)
			predict_row(p, p - stride, width, 4, 4);
		else
			predict_row(p, p - stride, width, 3, 4);
	}
}
