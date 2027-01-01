/* VP8 key frames for WebP. The caller queues pictures, then codes all of
 * them at once. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "../lines.h"
#include "../options.h"
#include "../output.h"
#include "../unseen.h"

typedef struct Vp8 Vp8;

/* Search and quantization settings. */
typedef struct {
	int step;                  /* quantizer index of the waves, 0 to 127 */
	/* Added to it for the means of blocks, for the averages of a macroblock, and for the means of
	 * colors: at most 15 more or less */
	int mean, second, chroma_mean;
	/* Added to a magnitude before it is rounded down is 1/2 minus this. */
	float dead_dc, dead_ac, dead_chroma;
	/* The least strength of a wave of brightness that gets a level, in steps: for the longest waves, and
	 * how much more for each shorter kind */
	float least, least_slope;
	int filter;                /* loop filter level, -1 to derive it */
	/* Squared error units for each bit of a mode */
	float mode_weight, chroma_weight;
	/* The same in units of step^2 for each bit of a 4x4 mode, and for having them */
	float submode_weight, split_penalty;
	/* How much the mean of 8 x 8 samples may be wrong, in levels, see native/proofs/Spec/Loss.lean. 0 if no colors should move for the light. */
	float allowed;
	int most_coarser;          /* If they move, the steps of the whole picture can grow by this: 1 or 2. */
	int parts;                 /* token partitions, 0 to choose */
	int symbols;               /* a large picture is coded in runs of these */
	/* EFFORT_FAST always takes the modes with the smallest errors, EFFORT_SMALL always those that cost the least. Otherwise it
	 * depends on the size of a picture. */
	enum Effort effort;
	int guesses;               /* Frames of an animation choose their modes with a guess of the bits, and not only by the errors. */
	int varied;                /* Macroblocks of still pictures can have finer or coarser steps, by how well they hide errors. */
} Vp8Tuning;

enum { VP8_QUEUE = 32, VP8_SIDE = 16383 };

/* A group of 2 x 2 pixels is faint if none of them has this much alpha. Only such a group can get the color of the pixels around it. */
enum { FAINT = 114 };

/* What a proof has to know about the encoder: only encoder.c sees the size of
 * a Vp8. It also has variables of its own, and lists them here for its own
 * proofs. */
#ifdef CBMC
extern const size_t vp8_bytes;
#endif
#ifndef VP8_VARIABLES
#define VP8_VARIABLES
#endif
#define VP8(v) object(v, vp8_bytes)
#define VP8_SIZES(width, height) ((width) >= 1 && (width) <= VP8_SIDE && (height) >= 1 && (height) <= VP8_SIDE)
/* The bytes of planes with complete macroblocks: brightness, then colors */
#define VP8_BRIGHTNESS(width, height) ((size_t) (((width) + 15) & ~15) * (((height) + 15) & ~15))
#define VP8_PLANES(width, height) (VP8_BRIGHTNESS(width, height) / 2 * 3)

#define VP8_MACROBLOCKS(width, height) ((((width) + 15) >> 4) * (((height) + 15) >> 4))

/* The macroblocks of a picture. Proof: products */
static inline int
macroblocks(int w, int h)
PROMISE(
	needs(VP8_SIZES(w, h))
	writes()
	gives(returned == VP8_MACROBLOCKS(w, h) && returned >= 1 && returned <= 1 << 20 && (w > 8192 || h > 8192 || returned <= 1 << 18))
	gives((uint32_t) returned == PRODUCT((h + 15) >> 4, (w + 15) >> 4))
)
{
	return ((w + 15) >> 4) * ((h + 15) >> 4);
}

/* Any quality is allowed. */
void vp8_tuning(Vp8Tuning *t, int quality)
PROMISE(
	needs(object(t, sizeof(Vp8Tuning)))
	writes(*t)
	gives(t->step >= 0 && t->step <= 127)
);
/* The same for a photo that comes as planes, so from a JPEG or a lossy WebP file. It has errors already, so its waves can be slightly
 * coarser, and its means don't need the finest steps. The effort doesn't matter here: it decides how to look for modes, and which waves are left out. */
void vp8_tune_photo(Vp8Tuning *t)
PROMISE(
	needs(object(t, sizeof(Vp8Tuning)) && t->step >= 0 && t->step <= 127)
	writes(*t)
	gives(t->step >= 0 && t->step <= 127)
);
/* The step for waves of brightness */
int vp8_step(int quality)
PROMISE(needs(1) writes() gives(returned >= 4 && returned <= 284));
Vp8 *vp8_new(const Vp8Tuning *t)
PROMISE(
	needs(object(t, sizeof(Vp8Tuning)))
	writes(heap VP8_VARIABLES)
	gives(returned == NULL || VP8(returned))
);
void vp8_free(Vp8 *v)
PROMISE(
	needs(v == NULL || VP8(v))
	writes(v != NULL: whole(v); heap)
	frees(v)
);

/* Queue a picture of BGRA pixels. alpha is its alpha plane without row
 * padding, or NULL when every pixel is opaque. It can hide more pixels than those that
 * are transparent. If the picture is a frame of an animation, it is moving: then all
 * that nobody sees is left out. Returns 0 if memory runs out. The pixels are not used after
 * this call. The memory for a large picture is only bounded if it is the first one in the queue. */
int vp8_add(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const uint8_t *alpha, int moving)
PROMISE(
	needs(VP8(v) && VP8_SIZES(width, height) && stride >= 4 * width && stride <= 1 << 16)
	needs(object(bgra, (size_t) stride * (height - 1) + 4 * width))
	needs(alpha == NULL || object(alpha, (size_t) width * height))
	writes(whole(v), heap VP8_VARIABLES)
);
/* The same for an opaque picture. unseen has an entry for each macroblock, row by row. */
int vp8_add_visible(Vp8 *v, const uint8_t *bgra, int stride, int width, int height, const Unseen *unseen)
PROMISE(
	needs(VP8(v) && VP8_SIZES(width, height) && stride >= 4 * width && stride <= 1 << 16)
	needs(object(bgra, (size_t) stride * (height - 1) + 4 * width))
	needs(object(unseen, sizeof(Unseen) * VP8_MACROBLOCKS(width, height)))
	writes(whole(v), heap VP8_VARIABLES)
);
/* Brightness, and colors with half the stride and half as many rows. The last
 * of these stand for a single column or row if the size is odd. */
typedef struct {
	const uint8_t *y, *u, *v;
	int stride;
} Vp8Planes;
#define VP8_COLORS(stride, width, height) ((size_t) (stride) / 2 * (((height) - 1) >> 1) + (((width) + 1) >> 1))
/* The same for such planes. unseen can be NULL. */
int vp8_add_visible_planes(Vp8 *v, const Vp8Planes *p, int width, int height, const Unseen *unseen)
PROMISE(
	needs(VP8(v) && VP8_SIZES(width, height) && object(p, sizeof(*p)) && p->stride % 16 == 0 && p->stride >= width && p->stride <= 1 << 16)
	needs(object(p->y, (size_t) p->stride * (height - 1) + width))
	needs(object(p->u, VP8_COLORS(p->stride, width, height)) && object(p->v, VP8_COLORS(p->stride, width, height)))
	needs(unseen == NULL || object(unseen, sizeof(Unseen) * VP8_MACROBLOCKS(width, height)))
	writes(whole(v), heap VP8_VARIABLES)
);
/* The same for an opaque picture with separate brightness and colors. These
 * planes consist of complete macroblocks, and follow each other: brightness,
 * then U and V with half the stride and half as many rows. */
int vp8_add_planes(Vp8 *v, const uint8_t *planes, int width, int height)
PROMISE(
	needs(VP8(v) && VP8_SIZES(width, height) && object(planes, VP8_PLANES(width, height)))
	writes(whole(v), heap VP8_VARIABLES)
);
static inline int vp8_stride(int width) { return (width + 15) & ~15; }
static inline int vp8_rows(int height) { return (height + 15) & ~15; }
/* Code the queued pictures. Returns 0 if memory runs out, or if a part of a
 * picture is too large for the format. This takes more than 16000 macroblocks,
 * and modes which are as unlikely as possible. */
int vp8_flush(Vp8 *v)
PROMISE(
	needs(VP8(v))
	writes(whole(v), heap VP8_VARIABLES)
);
/* Memory use of the queue, in units of four bytes. */
size_t vp8_symbols(const Vp8 *v)
PROMISE(needs(VP8(v)) writes());
/* Of the payload which vp8_write() is going to append */
size_t vp8_size(const Vp8 *v, int index)
PROMISE(needs(VP8(v)) writes());
/* Append a VP8 payload, once before the next call of vp8_add. This frees its
 * parts on the way. Returns 0 if memory runs out. */
int vp8_write(Vp8 *v, int index, Output *out)
PROMISE(
	needs(VP8(v) && object(out, sizeof(Output)))
	writes(whole(v), *out, heap)
	gives(!returned || OUTPUT_LONGER(out, before))
);
