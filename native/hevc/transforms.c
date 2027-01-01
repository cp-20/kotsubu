/* Scaling and transforms: ITU-T H.265, section 8.6 */
#include <string.h>
#include "../simd.h"
#include "transforms.h"

const int8_t hevc_angles[35] = {
	0, 0, 32, 26, 21, 17, 13, 9, 5, 2, 0, -2, -5, -9, -13, -17, -21, -26, -32, -26, -21, -17, -13, -9, -5, -2, 0, 2, 5, 9, 13, 17, 21, 26, 32
};
const int16_t hevc_slopes[35] = {
	0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4096, -1638, -910, -630, -482, -390, -315, -256, -315, -390, -482, -630, -910, -1638, -4096
};

int
hevc_color_qp(const Sequence *s, int qp)
{
	static const uint8_t less[14] = { 29, 30, 31, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37 };
	if (s->chroma != 1)
		return qp < 51 ? qp : 51;
	return qp < 30 ? qp : qp < 44 ? less[qp - 30] : qp - 6;
}

int
hevc_same_tile(const Picture *p, int column, int row, int other_column, int other_row)
{
	for (int i = 1; i < p->columns; i++)
		if ((column < p->column[i]) != (other_column < p->column[i]))
			return 0;
	for (int i = 1; i < p->rows; i++)
		if ((row < p->row[i]) != (other_row < p->row[i]))
			return 0;
	return 1;
}

/* Section 8.6.4.2: the first column for each frequency. The others are the same
 * numbers in another order. */
static const int8_t waves[32] = {
	64, 90, 90, 90, 89, 88, 87, 85, 83, 82, 80, 78, 75, 73, 70, 67, 64, 61, 57, 54, 50, 46, 43, 38, 36, 31, 25, 22, 18, 13, 9, 4
};
static const int8_t sines[4][4] = { { 29, 55, 74, 84 }, { 74, 74, 0, -74 }, { 84, -29, -74, 55 }, { 55, -84, 74, -29 } };

/* The value of a cosine with 128 steps for a period */
static int
wave(int frequency, int sample)
{
	int angle = frequency * (2 * sample + 1) & 127;
	int sign = 1;
	if (angle > 64)
		angle = 128 - angle;
	if (angle > 32) {
		angle = 64 - angle;
		sign = -1;
	}
	return angle == 32 ? 0 : !frequency ? 64 : sign * waves[angle];
}

static int32_t
limited(int64_t value)
{
	return value < -32768 ? -32768 : value > 32767 ? 32767 : value;
}

/* Section 8.6.4 */
static void
transform(int size, int sine, const int32_t *from, int32_t *to, int shift)
{
	const int n = 1 << size;
	int32_t between[32 * 32];
	for (int pass = 0; pass < 2; pass++) {
		const int32_t *const in = pass ? between : from;
		int32_t *const out = pass ? to : between;
		const int bits = pass ? shift : 7;
		for (int i = 0; i < n; i++)
			for (int j = 0; j < n; j++) {
				int64_t sum = 1 << (bits - 1);
				for (int k = 0; k < n; k++)
					sum += (int64_t) (sine ? sines[k][j] : wave(k << (5 - size), j)) * (pass ? in[i * n + k] : in[k * n + i]);
				if (pass)
					out[i * n + j] = sum >> bits;
				else
					out[j * n + i] = limited(sum >> bits);
			}
	}
}

/* The factors of a square, or NULL if all of them are 16. The first one of the largest
 * blocks is special. */
static const uint8_t *
factors_of(const Sequence *s, const Picture *p, const Block *b, int plane, int square, uint8_t same[16])
{
	const Factors *const f = &p->factor;
	const int size = b->size;
	if (!s->factors || (b->kind == SKIPPED && size > 2))
		return NULL;
	if (size < 5)
		return (size == 2 ? f->by_4[plane] : size == 3 ? f->by_8[plane] : f->by_16[plane]) + 16 * square;
	memset(same, f->by_32[plane][square], 16);
	if (!square)
		same[0] = f->first_32[plane];
	return same;
}

void
hevc_scale(const Sequence *s, const Picture *p, const Block *b, int plane, int16_t *levels, int w, int h)
{
	static const uint8_t scales[6] = { 40, 45, 51, 57, 64, 72 };
	const int less = s->bits[plane > 0] + b->size - 5 - b->qp / 6, down = less > 0 ? less : 0, up = less < 0 ? -less : 0;
	const vec half = wasm_i32x4_splat(1 << down >> 1), most = wasm_i32x4_splat(1 << 16), least = wasm_i32x4_splat(-(1 << 16));
	/* Most levels are small. Then one product with 15 bits behind the point has the same results. */
	const int scale = scales[b->qp % 6], largest = (s->factors ? p->factor.largest : 16) * scale, more = __builtin_clz(largest) - 17, rest = 15 - down - more;
	const int small = !up && more >= 0 && rest >= 0 && (int) b->most << rest < 1 << 15;
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++) {
			const int square = (y << (b->size - 2)) + x;
			uint8_t same[16];
			const uint8_t *const factors = factors_of(s, p, b, plane, square, same);
			for (int i = 0; small && i < 16; i += 8) {
				int16_t *const at = levels + 16 * square + i;
				const vec factor = wasm_i16x8_mul(factors ? wasm_u16x8_load8x8(factors + i) : wasm_i16x8_splat(16), wasm_i16x8_splat(scale << more));
				wasm_v128_store(at, wasm_i16x8_q15mulr_sat(wasm_i16x8_shl(wasm_v128_load(at), rest), factor));
			}
			for (int i = 0; !small && i < 16; i += 8) {
				int16_t *const at = levels + 16 * square + i;
				const vec v = wasm_v128_load(at);
				const vec factor = wasm_i16x8_mul(factors ? wasm_u16x8_load8x8(factors + i) : wasm_i16x8_splat(16), wasm_i16x8_splat(scales[b->qp % 6]));
				vec a[2] = { wasm_i32x4_extmul_low_i16x8(v, factor), wasm_i32x4_extmul_high_i16x8(v, factor) };
				for (int j = 0; j < 2; j++) {
					a[j] = wasm_i32x4_shr(wasm_i32x4_add(a[j], half), down);
					/* Larger ones have no place in 16 bits anyway. */
					if (up)
						a[j] = wasm_i32x4_shl(wasm_i32x4_min(wasm_i32x4_max(a[j], least), most), up);
				}
				wasm_v128_store(at, wasm_i16x8_narrow_i32x4(a[0], a[1]));
			}
		}
}

void
hevc_difference(const Sequence *s, const Picture *p, const Block *b, int plane, int16_t *levels, int32_t *rest)
{
	const int size = b->size, n = 1 << size, bits = s->bits[plane > 0];
	int32_t scaled[32 * 32];
	if (b->kind != EXACT)
		hevc_scale(s, p, b, plane, levels, n / 4, n / 4);
	for (int y = 0; y < n; y++)
		for (int x = 0; x < n; x++)
			scaled[y * n + x] = levels[16 * ((y >> 2 << (size - 2)) + (x >> 2)) + level_place(x & 3, y & 3)];
	memset(levels, 0, 2 * n * n);
	if (b->kind == TRANSFORM) {
		transform(size, size == 2 && !plane, scaled, rest, 20 - bits);
		return;
	}
	const int turned = s->rotates && n == 4;
	for (int i = 0; i < n * n; i++) {
		const int value = scaled[turned ? n * n - 1 - i : i];
		rest[i] = b->kind == EXACT ? value : (value * (32 << size) + (1 << (19 - bits))) >> (20 - bits);
	}
	if (s->straight && (b->mode == 10 || b->mode == 26))
		for (int i = 0; i < n * n; i++)
			if (b->mode == 10 ? i % n > 0 : i >= n)
				rest[i] += rest[b->mode == 10 ? i - 1 : i - n];
}
