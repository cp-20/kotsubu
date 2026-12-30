/* The inverse transforms as the specification has them, section 7.13.2, for
 * blocks with such large waves that the fast ones could leave 16 bits */
#pragma once
#include <stdint.h>
#include <string.h>

/* These run once for a picture, or for few blocks. */
#pragma clang attribute push(__attribute__((minsize)), apply_to = function)

/* 4096 * cos(pi / 128 * angle) */
static int
cosine(int angle)
{
	static const int16_t quarter[65] = {
		4096, 4095, 4091, 4085, 4076, 4065, 4052, 4036, 4017, 3996, 3973, 3948, 3920, 3889, 3857, 3822,
		3784, 3745, 3703, 3659, 3612, 3564, 3513, 3461, 3406, 3349, 3290, 3229, 3166, 3102, 3035, 2967,
		2896, 2824, 2751, 2675, 2598, 2520, 2440, 2359, 2276, 2191, 2106, 2019, 1931, 1842, 1751, 1660,
		1567, 1474, 1380, 1285, 1189, 1092, 995, 897, 799, 700, 601, 501, 401, 301, 201, 101, 0
	};
	angle &= 255;
	return angle <= 64 ? quarter[angle] : angle <= 128 ? -quarter[128 - angle] :
		angle <= 192 ? -quarter[angle - 128] : quarter[256 - angle];
}

static int
reversed_bits(int bits, int x)
{
	int r = 0;
	for (int i = 0; i < bits; i++)
		r |= (x >> i & 1) << (bits - 1 - i);
	return r;
}

/* Numbers of a transform, and whether all of them had 16 bits so far */
typedef struct {
	int32_t t[32];
	int large;
} Numbers;

static void
put_number(Numbers *n, int i, int x)
{
	n->large |= x != (int16_t) x;
	n->t[i] = (int16_t) x;
}

static void
turn_numbers(Numbers *n, int a, int b, int angle, int flip)
{
	const int c = cosine(angle), s = cosine(angle - 64), p = n->t[a], q = n->t[b];
	put_number(n, flip ? b : a, (int) (((int64_t) p * c - (int64_t) q * s + 2048) >> 12));
	put_number(n, flip ? a : b, (int) (((int64_t) p * s + (int64_t) q * c + 2048) >> 12));
}

static void
add_numbers(Numbers *n, int a, int b, int flip)
{
	const int first = flip ? b : a, second = flip ? a : b, p = n->t[first], q = n->t[second];
	put_number(n, first, p + q);
	put_number(n, second, p - q);
}

/* 2^log waves become numbers. */
static void
careful_cosine(Numbers *n, int log)
{
#define B(a, b, angle, flip) turn_numbers(n, a, b, angle, flip)
#define H(a, b, flip) add_numbers(n, a, b, flip)
#define EACH(i, count) for (int i = 0; i < count; i++)
	int32_t copy[32];
	memcpy(copy, n->t, sizeof(copy));
	EACH(i, 1 << log) n->t[i] = copy[reversed_bits(log, i)];
	if (log == 5) EACH(i, 8) B(16 + i, 31 - i, 6 + (reversed_bits(3, 7 - i) << 3), 0);
	if (log >= 4) EACH(i, 4) B(8 + i, 15 - i, 12 + (reversed_bits(2, 3 - i) << 4), 0);
	if (log == 5) EACH(i, 8) H(16 + 2 * i, 17 + 2 * i, i & 1);
	if (log >= 3) EACH(i, 2) B(4 + i, 7 - i, 56 - 32 * i, 0);
	if (log >= 4) EACH(i, 4) H(8 + 2 * i, 9 + 2 * i, i & 1);
	if (log == 5) EACH(i, 2) EACH(j, 2) B(30 - 4 * i - j, 17 + 4 * i + j, 24 + (j << 6) + ((1 - i) << 5), 1);
	EACH(i, 2) B(2 * i, 2 * i + 1, 32 + 16 * i, 1 - i);
	if (log >= 3) EACH(i, 2) H(4 + 2 * i, 5 + 2 * i, i);
	if (log >= 4) EACH(i, 2) B(14 - i, 9 + i, 48 + 64 * i, 1);
	if (log == 5) EACH(i, 4) EACH(j, 2) H(16 + 4 * i + j, 19 + 4 * i - j, i & 1);
	EACH(i, 2) H(i, 3 - i, 0);
	if (log >= 3) B(6, 5, 32, 1);
	if (log >= 4) EACH(i, 2) EACH(j, 2) H(8 + 4 * i + j, 11 + 4 * i - j, i);
	if (log == 5) EACH(i, 4) B(29 - i, 18 + i, 48 + (i >> 1) * 64, 1);
	if (log >= 3) EACH(i, 4) H(i, 7 - i, 0);
	if (log >= 4) EACH(i, 2) B(13 - i, 10 + i, 32, 1);
	if (log == 5) EACH(i, 2) EACH(j, 4) H(16 + i * 8 + j, 23 + i * 8 - j, i);
	if (log >= 4) EACH(i, 8) H(i, 15 - i, 0);
	if (log == 5) {
		EACH(i, 4) B(27 - i, 20 + i, 32, 1);
		EACH(i, 16) H(i, 31 - i, 0);
	}
#undef B
#undef H
#undef EACH
}

/* Add waves to the pixels of a block with sides of 2^log. They have a column
 * for each wave across, up to 16. Returns 0 and changes nothing if a number
 * needs more than 16 bits. Then decoders would show different pixels. */
static int
careful_inverse(const int16_t *waves, int log, uint8_t *at, int pitch)
{
	const int size = 1 << log, given = size < 16 ? size : 16, shift = log < 4 ? log - 2 : 2;
	int16_t rows[16][32], sums[32][32];
	int large = 0;
	for (int y = 0; y < given; y++) {
		Numbers n = { 0 };
		for (int u = 0; u < given; u++)
			n.t[u] = waves[u * given + y];
		careful_cosine(&n, log);
		large |= n.large;
		for (int x = 0; x < size; x++)
			rows[y][x] = (n.t[x] + (1 << shift >> 1)) >> shift;
	}
	for (int x = 0; x < size; x++) {
		Numbers n = { 0 };
		for (int y = 0; y < given; y++)
			n.t[y] = rows[y][x];
		careful_cosine(&n, log);
		large |= n.large;
		for (int y = 0; y < size; y++)
			sums[y][x] = (n.t[y] + 8) >> 4;
	}
	if (large)
		return 0;
	for (int y = 0; y < size; y++) {
		for (int x = 0; x < size; x++) {
			const int value = at[y * pitch + x] + sums[y][x];
			at[y * pitch + x] = value < 0 ? 0 : value > 255 ? 255 : value;
		}
	}
	return 1;
}

#pragma clang attribute pop
