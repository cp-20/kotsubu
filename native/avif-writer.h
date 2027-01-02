/* AVIF files: still pictures and animations, with the encoder for AV1 in av1/
 *
 * Colors have 8 bits. Transparency is a second picture without colors. A file only has one if a pixel is
 * transparent. */
#pragma once
#include "options.h"
#include "output.h"

typedef struct AvifWriter AvifWriter;

/* What a picture is made of: RGBA pixels, or the brightness and then both colors as in JPEG files. The colors can
 * have half the size. All planes have complete blocks of 16 x 16 pixels: what is behind the picture repeats its edge. */
enum AvifInput { AVIF_PIXELS, AVIF_HALVED, AVIF_WHOLE };
static inline size_t
avif_input_size(int width, int height, enum AvifInput input)
{
	const size_t blocks = (size_t) ((width + 15) & ~15) * ((height + 15) & ~15);
	return input == AVIF_PIXELS ? (size_t) 4 * width * height : input == AVIF_HALVED ? blocks * 3 / 2 : blocks * 3;
}

typedef struct {
	int width, height;           /* up to 8192 */
	int quality;                 /* 1 to 100, which is without loss */
	enum AvifInput input;        /* not planes for a file without loss */
	int halved;                  /* one color for 2 x 2 pixels in the file */
	int frames;                  /* more than one for an animation */
	unsigned plays;              /* of an animation, or 0 if it never ends */
	enum Effort effort;
	int searched;                /* for a still picture with EFFORT_SMALL: try all shapes of blocks, which takes about 8 times as long */
	int opaque;                  /* avif_add() refuses pixels that are transparent */
	/* What the colors mean, if it isn't sRGB: an ICC profile, or two numbers of ITU-T H.273 for the primary colors and the
	 * curve. This has to stay until the end. A file without loss should get a profile. It has red, green and blue instead of brightness, and FFmpeg
	 * only sees that next to the numbers of sRGB. So it has these, and the profile counts more. */
	const uint8_t *colors;
	size_t colors_size;
} AvifSettings;

/* NULL if memory runs out */
AvifWriter *avif_new(const AvifSettings *settings);
void avif_free(AvifWriter *w);
/* Add the next frame, for some milliseconds: at least one. `before` has the pixels of the last frame, or is NULL for the first
 * one. Later ones only differ from it in rows from `top` to before `bottom`. Returns 0 if memory runs out, or if
 * the pixels are refused. */
int avif_add(AvifWriter *w, const uint8_t *data, const uint8_t *before, int top, int bottom, unsigned duration);
/* The last frame stays for so many milliseconds more. Returns 0 if that takes another frame. */
int avif_longer(AvifWriter *w, unsigned duration);
/* From the next frame on, an animation has another quality from 1 to 99. */
void avif_set_quality(AvifWriter *w, int quality);
/* Another number than in the settings */
void avif_set_plays(AvifWriter *w, unsigned plays);
/* How many bytes all frames have so far */
size_t avif_size(const AvifWriter *w);
/* Write the file after the last frame. */
int avif_finish(AvifWriter *w, Output *out);
