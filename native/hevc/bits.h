/* Reads the headers of a unit: ITU-T H.265, sections 7.2 and 9.2 */
#pragma once
#include <stdint.h>

typedef struct {
	const uint8_t *data;
	/* The next byte is at `at`. After the last one, there are zeros. */
	uint32_t size, at;
	/* The last bytes, and how many bits of them are still unread */
	uint64_t window;
	int left;
	/* A number was too long or beyond its limits. */
	int wrong;
} Bits;

static inline Bits
bits_of(const uint8_t *data, uint32_t size)
{
	return (Bits) { data, size, 0, 0, 0, 0 };
}

/* Two zeros and a 3 are only two zeros, so that units can't look like the start
 * of others. */
static inline int
is_stuffing(const uint8_t *data, uint32_t at)
{
	return at >= 2 && data[at] == 3 && !data[at - 1] && !data[at - 2];
}

/* Up to 32 bits */
static inline uint32_t
take(Bits *b, int n)
{
	while (b->left < n) {
		if (b->at < b->size && is_stuffing(b->data, b->at))
			b->at++;
		b->window = b->window << 8 | (b->at < b->size ? b->data[b->at++] : 0);
		b->left += 8;
	}
	b->left -= n;
	return (uint32_t) (b->window >> b->left & ((1ull << n) - 1));
}

static inline void
skip(Bits *b, int n)
{
	for (; n > 32; n -= 32)
		take(b, 32);
	take(b, n);
}

/* ue(v): a number up to `most`, but always below 2^21 */
static inline uint32_t
number(Bits *b, uint32_t most)
{
	int zeros = 0;
	while (zeros <= 20 && !take(b, 1))
		zeros++;
	const uint32_t value = zeros <= 20 ? (1u << zeros) - 1 + take(b, zeros) : ~0u;
	if (value <= most)
		return value;
	b->wrong = 1;
	return 0;
}

#define ANY 0x7fffffffu

/* se(v) */
static inline int
signed_number(Bits *b, int least, int most)
{
	const uint32_t code = number(b, ANY);
	const int value = code & 1 ? (int) (code >> 1) + 1 : -(int) (code >> 1);
	if (value >= least && value <= most)
		return value;
	b->wrong = 1;
	return 0;
}

/* Where the next whole byte is, after a bit that is 1 and zeros up to there */
static inline uint32_t
next_byte(Bits *b)
{
	take(b, 1);
	return b->at;
}
