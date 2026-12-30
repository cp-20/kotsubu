/* Where the frames of an animated PNG file are, for the proofs of ../../apng.c.
 *
 * apng_says_begin() is the first chunk of a file, and apng_says_chunk() goes on to the next one. apng_says_counts() is what a
 * frame counts with. The reader takes the same steps and remembers them in an ApngWalk. lean.mjs translates these functions,
 * and ../Spec/ApngCounted.lean proves that they lead to the frames of the definition. */
#pragma once

typedef struct {
	/* The next chunk */
	uint32_t at;
	/* It is IEND, or incomplete. */
	uint32_t ended;
	/* The last acTL chunk so far, or 0 */
	uint32_t control;
	/* How many fcTL chunks there were, and the last one */
	uint32_t frames, frame;
} ApngWalk;

#define APNG_FOUR(d, i) (16777216u * (d)[i] + 65536u * (d)[(i) + 1] + 256u * (d)[(i) + 2] + (d)[(i) + 3])
#define APNG_NAMED(a, b, c, d) (16777216u * (a) + 65536u * (b) + 256u * (c) + (d))
#define APNG_NAMED_ACTL APNG_NAMED(97u, 99u, 84u, 76u)
#define APNG_NAMED_FCTL APNG_NAMED(102u, 99u, 84u, 76u)
#define APNG_NAMED_IEND APNG_NAMED(73u, 69u, 78u, 68u)

static ApngWalk
apng_says_begin(void)
{
	return (ApngWalk) { .at = 8, .ended = 0, .control = 0, .frames = 0, .frame = 0 };
}

static ApngWalk
apng_says_end(ApngWalk now)
{
	return (ApngWalk) { .at = now.at, .ended = 1, .control = now.control, .frames = now.frames, .frame = now.frame };
}

static ApngWalk
apng_says_chunk(ApngWalk now, const uint8_t *data, uint32_t size)
{
	if (now.ended || size - now.at < 12)
		return apng_says_end(now);
	const uint32_t length = APNG_FOUR(data, now.at), name = APNG_FOUR(data, now.at + 4);
	if (length > size - now.at - 12 || name == APNG_NAMED_IEND)
		return apng_says_end(now);
	return (ApngWalk) { .at = now.at + 12 + length, .ended = 0, .control = name == APNG_NAMED_ACTL ? now.at : now.control,
		.frames = name == APNG_NAMED_FCTL ? now.frames + 1 : now.frames, .frame = name == APNG_NAMED_FCTL ? now.at : now.frame };
}

/* The size of the canvas in the IHDR chunk, which is the first one */
static int
apng_says_canvas(const uint8_t *data, int w, int h)
{
	return w == (int) APNG_FOUR(data, 16) && h == (int) APNG_FOUR(data, 20);
}

/* How many frames there are, from an acTL chunk. No limit is as high as 2^30. */
static int
apng_says_frames(const uint8_t *data, uint32_t chunk, uint32_t frames)
{
	const uint32_t all = APNG_FOUR(data, chunk + 8);
	return frames == (all < 1073741824u ? all : 1073741824u);
}

/* Whether the frame of this fcTL chunk has this place, and whether it is taken away before another one is drawn */
static int
apng_says_counts(const uint8_t *chunk, int x, int y, int w, int h, int gone)
{
	return w == (int) APNG_FOUR(chunk, 12) && h == (int) APNG_FOUR(chunk, 16) &&
		x == (int) APNG_FOUR(chunk, 20) && y == (int) APNG_FOUR(chunk, 24) && (gone == 0) == (chunk[32] == 0);
}

/* The delay fraction and the two independent bytes of an fcTL header.
 * A denominator of zero means 100 parts per second. */
static int
apng_says_display(const uint8_t *chunk, uint32_t time, uint32_t parts, int blend, int gone)
{
	const uint32_t unit = 256u * chunk[30] + chunk[31];
	return time == 256u * chunk[28] + chunk[29] && parts == (unit ? unit : 100) && blend == chunk[33] && gone == chunk[32];
}
