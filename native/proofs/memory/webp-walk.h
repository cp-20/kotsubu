/* Where the frames of an animated WebP file are, for the proofs of ../../webp-file.c and ../../webp-animation.c.
 *
 * webp_says_file() begins with the first chunk of a file, webp_says_inside() with the first one in a frame, and
 * webp_says_chunk() goes on to the next one. webp_says_place() and webp_says_size() are what a frame counts with. The readers
 * take the same steps and remember them in a WebpWalk. lean.mjs translates these functions, and ../Spec/WebpCounted.lean proves that they
 * lead to the frames of the definition. */
#pragma once

typedef struct {
	/* The next chunk, and the end of all of them */
	uint32_t at, end;
	/* There is no complete chunk any more. */
	uint32_t ended;
	/* The first VP8X chunk so far, or 0 */
	uint32_t canvas;
	/* How many ANMF chunks there were, and the last one */
	uint32_t frames, frame;
	/* The first VP8 or VP8L chunk, or 0 */
	uint32_t picture;
} WebpWalk;

#define WEBP_TWO(d, i) ((d)[i] + 256u * (d)[(i) + 1])
#define WEBP_THREE(d, i) (WEBP_TWO(d, i) + 65536u * (d)[(i) + 2])
#define WEBP_FOUR(d, i) (WEBP_THREE(d, i) + 16777216u * (d)[(i) + 3])
#define WEBP_NAMED(a, b, c, d) ((a) + 256u * (b) + 65536u * (c) + 16777216u * (d))
#define WEBP_NAMED_VP8X WEBP_NAMED(86u, 80u, 56u, 88u)
#define WEBP_NAMED_ANMF WEBP_NAMED(65u, 78u, 77u, 70u)
#define WEBP_NAMED_VP8 WEBP_NAMED(86u, 80u, 56u, 32u)
#define WEBP_NAMED_VP8L WEBP_NAMED(86u, 80u, 56u, 76u)

/* The next chunk begins at an even place, unless this is the end. */
#define WEBP_BEHIND(at, size, end) ((at) + 8 + (size) + ((size) % 2 && (size) < (end) - (at) - 8 ? 1u : 0u))

static WebpWalk
webp_says_file(const uint8_t *data, uint32_t size)
{
	const uint32_t length = WEBP_FOUR(data, 4);
	return (WebpWalk) { .at = 12, .end = length < size - 8 ? length + 8 : size,
		.ended = 0, .canvas = 0, .frames = 0, .frame = 0, .picture = 0 };
}

static WebpWalk
webp_says_inside(const uint8_t *data, uint32_t frame)
{
	return (WebpWalk) { .at = frame + 24, .end = frame + 8 + WEBP_FOUR(data, frame + 4),
		.ended = 0, .canvas = 0, .frames = 0, .frame = 0, .picture = 0 };
}

static WebpWalk
webp_says_end(WebpWalk now)
{
	return (WebpWalk) { .at = now.at, .end = now.end, .ended = 1, .canvas = now.canvas, .frames = now.frames, .frame = now.frame,
		.picture = now.picture };
}

static WebpWalk
webp_says_chunk(WebpWalk now, const uint8_t *data)
{
	if (now.ended || now.end - now.at < 8)
		return webp_says_end(now);
	const uint32_t name = WEBP_FOUR(data, now.at), size = WEBP_FOUR(data, now.at + 4);
	if (size > now.end - now.at - 8)
		return webp_says_end(now);
	return (WebpWalk) { .at = WEBP_BEHIND(now.at, size, now.end), .end = now.end, .ended = 0,
		.canvas = now.canvas == 0 && name == WEBP_NAMED_VP8X ? now.at : now.canvas,
		.frames = name == WEBP_NAMED_ANMF ? now.frames + 1 : now.frames, .frame = name == WEBP_NAMED_ANMF ? now.at : now.frame,
		.picture = now.picture == 0 && (name == WEBP_NAMED_VP8 || name == WEBP_NAMED_VP8L) ? now.at : now.picture };
}

/* The size of the canvas in a VP8X chunk */
static int
webp_says_canvas(const uint8_t *chunk, int w, int h)
{
	return w == (int) (1 + WEBP_THREE(chunk, 12)) && h == (int) (1 + WEBP_THREE(chunk, 15));
}

/* The size of the picture in a VP8 or VP8L chunk */
static int
webp_says_size(const uint8_t *chunk, int w, int h)
{
	if (WEBP_FOUR(chunk, 0) == WEBP_NAMED_VP8L) {
		const uint32_t sides = WEBP_FOUR(chunk, 9);
		return w == (int) (1 + sides % 16384) && h == (int) (1 + sides / 16384 % 16384);
	}
	return w == (int) (WEBP_TWO(chunk, 14) % 16384) && h == (int) (WEBP_TWO(chunk, 16) % 16384);
}

/* Whether the frame in this ANMF chunk begins at this place, and whether it is taken away before another one is drawn */
static int
webp_says_place(const uint8_t *chunk, int x, int y, int gone)
{
	return x == (int) (2 * WEBP_THREE(chunk, 8)) && y == (int) (2 * WEBP_THREE(chunk, 11)) && (gone == 0) == (chunk[23] % 2 == 0);
}

/* The duration and the two independent flags of an ANMF header. */
static int
webp_says_display(const uint8_t *chunk, int time, int blend, int gone)
{
	return time == (int) WEBP_THREE(chunk, 20) && blend == (chunk[23] / 2 % 2 == 0) && gone == chunk[23] % 2;
}
