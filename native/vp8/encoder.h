/* VP8 key frames for WebP. The caller queues pictures, then codes all of
 * them at once. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../output.h"

typedef struct Vp8 Vp8;

/* Search and quantization settings. */
typedef struct {
	int step;                  /* quantizer index, 0 to 127 */
	int chroma_dc;             /* added to the index for chroma DC */
	/* Added to a magnitude before it is rounded down is 1/2 minus this. */
	float dead_dc, dead_ac, dead_chroma;
	int filter;                /* loop filter level, -1 to derive it */
	/* Squared error units for each bit of a mode. */
	float submode_weight, mode_weight, chroma_weight;
	float split_penalty;       /* squared error units / step^2 */
	int parts;                 /* token partitions, 0 to choose */
	int symbols;               /* a large picture is coded in runs of these */
} Vp8Tuning;

void vp8_tuning(Vp8Tuning *t, int quality);
Vp8 *vp8_new(const Vp8Tuning *t);
void vp8_free(Vp8 *v);

enum { VP8_QUEUE = 32 };

/* Queue a picture of BGRA pixels. alpha is its alpha plane without row
 * padding, or NULL when every pixel is opaque. Returns 0 if memory runs
 * out. The pixels are not used after this call. The memory for a large
 * picture is only bounded if it is the first one in the queue. */
int vp8_add(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const uint8_t *alpha);
/* The same for an opaque picture with separate brightness and colors. These
 * planes consist of complete macroblocks, and follow each other: brightness,
 * then U and V with half the stride and half as many rows. */
int vp8_add_planes(Vp8 *v, const uint8_t *planes, int width, int height);
static inline int vp8_stride(int width) { return (width + 15) & ~15; }
static inline int vp8_rows(int height) { return (height + 15) & ~15; }
/* Code the queued pictures. Returns 0 if memory runs out, or if a part of a
 * picture is too large for the format. This takes more than 16000 macroblocks,
 * and modes which are as unlikely as possible. */
int vp8_flush(Vp8 *v);
int vp8_count(const Vp8 *v);
/* Memory use of the queue, in units of four bytes. */
size_t vp8_symbols(const Vp8 *v);
size_t vp8_size(const Vp8 *v, int index);
/* Append a VP8 payload, once before the next call of vp8_add. This frees the
 * parts of a large one on the way. Returns 0 if memory runs out. */
int vp8_write(Vp8 *v, int index, Output *out);
