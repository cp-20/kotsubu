/* A reader of the 16-bit tokens in jpeg-writer.c. A row of zeros
 * can start with three full runs. When the signed level doesn't
 * fit in the token of its symbol, one raw token has its low bits. */
#pragma once

#define TOKEN_ZEROS(runs, tail) (16 * (runs) + (tail))
#define TOKEN_FIELD(first, power, last) ((first) * (power) + (last))
#define TOKEN_SIGN(field, ceiling) (2 * (field) < (ceiling) ? (field) + 1 - (ceiling) : (field))

#ifdef KNOWS_RARE_TOKENS
static int
jpeg_token_zeros(int runs, int tail)
{
	return TOKEN_ZEROS(runs, tail);
}

static int
jpeg_token_field(int first, int power, int last)
{
	return TOKEN_FIELD(first, power, last);
}

static int
jpeg_token_sign(int field, int ceiling)
{
	return TOKEN_SIGN(field, ceiling);
}
#endif

#ifdef CBMC
#define TOKEN_KIND(x, p) ((x) >> (p))
#define TOKEN_PLAIN(x, p) ((x) & ((1 << (p)) - 1))
#define TOKEN_WIDTH(x, p) (TOKEN_KIND(x, p) & 15)
#define TOKEN_TAIL(x, p) (TOKEN_KIND(x, p) >> 4 & 15)
#define TOKEN_EXTRA(n, p) ((n) > (p) ? (n) - (p) : 0)
#define TOKEN_HIGH(x, p) TOKEN_PLAIN(x, p)
#define TOKEN_LOW(t, p, extra) ((extra) ? TOKEN_PLAIN((t)[1], p) : 0)
#define TOKEN_VALUE(t, p, extra) TOKEN_FIELD(TOKEN_HIGH((t)[0], p), 1 << (extra), TOKEN_LOW(t, p, extra))
#define TOKEN_REST(t, p, extra) (!(extra) || (TOKEN_KIND((t)[1], p) == 15 + 16 * ((extra) - 1) && TOKEN_PLAIN((t)[1], p) < 1 << (extra)))
#define TOKEN_LEVEL(t, p, n, extra, level) (TOKEN_REST(t, p, extra) && TOKEN_VALUE(t, p, extra) < 1 << (n) && \
	TOKEN_SIGN(TOKEN_VALUE(t, p, extra), 1 << (n)) == (level))
#define TOKEN_LAST(t, p, set, zeros, size, level, n) ((n) > 0 && (n) <= 10 && \
	TOKEN_KIND((t)[0], p) >> 8 == (set) / 256 && TOKEN_ZEROS((zeros) / 16, TOKEN_TAIL((t)[0], p)) == (zeros) && \
	(size) == (zeros) / 16 + 1 + ((n) > (p)) && TOKEN_LEVEL(t, p, n, TOKEN_EXTRA(n, p), level))
#define TOKEN_RUN(t, p, set, z, k) ((z) < 16 * ((k) + 1) || (t)[k] == ((set) + 240) << (p))
#define TOKEN_EXACT(t, p, set, z, size, level) (TOKEN_RUN(t, p, set, z, 0) && TOKEN_RUN(t, p, set, z, 1) && TOKEN_RUN(t, p, set, z, 2) && \
	TOKEN_LAST((t) + (z) / 16, p, set, z, size, level, TOKEN_WIDTH((t)[(z) / 16], p)))
#define TOKEN_AC(level) ((level) != 0 && (level) >= -1023 && (level) <= 1023)
#define TOKEN_SAYS(t, p, set, z, size, level) (!TOKEN_AC(level) || ((set) != 0 && (set) != 256) || TOKEN_EXACT(t, p, set, z, size, level))
#define TOKEN_FROM(small, b, block, k) ((small) >= -123 && (small) <= 123 ? (int) (small) : (int) (b)->large[64 * (block) + PLACE[k]])
#define TOKEN_AT(b, at) TOKEN_FROM((b)->levels[at], b, (at) / 64, (at) % 64)
#define TOKEN_SKIPPED(l, i) (((int) (l)->place[FRONT + (i)] + 255 - (int) (l)->place[FRONT + (i) - 1]) % 64)
#define TOKEN_ODD(l, i, b, block, k, low) (TOKEN_FROM((l)->level[i], b, block, k) / (1 << (low)))
#ifdef VALUES
#define TOKEN_GIVES(...) gives(__VA_ARGS__)
#else
#define TOKEN_GIVES(...)
#endif
#endif
