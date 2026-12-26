/* The colors of SGI's LogLuv data, which cover all that eyes can see:
 * https://www.anyhere.com/gward/papers/jgtpap1.pdf */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"

enum LogKind { LOG_GRAY, LOG_COLORS, LOG_COLORS24 };

typedef struct {
	enum LogKind kind;
	double brightness[1024];       /* LOG_COLORS24: for each level */
	double part[256];              /* the others: 2 ^ ((i + 0.5) / 256) */
	/* LOG_COLORS24: the numbers of colors are in rows with this many before */
	uint16_t before[164];
} TiffLog;

void tiff_log_start(TiffLog *l, enum LogKind kind)
PROMISE(needs(object(l, sizeof(TiffLog))) writes(*l) gives(l->kind == kind));
/* Decode a row of w pixels to a gray level or red, green and blue. `bytes` has 4 * w bytes of room.
 * Returns how many bytes of the data it takes, or 0 if they don't suffice. */
size_t tiff_log_row(const TiffLog *l, const uint8_t *in, size_t size, uint8_t *bytes, uint8_t *out, int w)
PROMISE(
	needs(object(l, sizeof(TiffLog)) && size <= 1 << 28 && object(in, size) && w >= 1 && w <= 1 << 22)
	needs(object(bytes, 4 * w) && object(out, l->kind == LOG_GRAY ? w : 3 * w))
	writes(whole(bytes), whole(out))
	gives(returned <= size)
);
