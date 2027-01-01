/* What the chunks in front of the image data say, for the proofs of ../../png-reader.c.
 *
 * PngKnown has the numbers that PngReader has, with one color of its table and one sample of its key. Both can be any
 * one, so a proof about them is one about all. Only png_info_begin() and png_info_chunk() change it, once for each
 * chunk, and the reader has the same numbers behind each one (PNG_KNOWS in ../../png-reader.h). lean.mjs translates this
 * file to ../Spec/PngInfoFollowed.lean, and ../Spec/PngInfoSame.lean proves with it that they are those of the definition. */
#pragma once

typedef struct {
	/* The place of the next chunk */
	uint32_t at;
	uint32_t w, h, depth, type, interlaced, alpha, entries, color, keyed, sample;
	uint32_t gamma, known, moving, framed;
	/* The data of the iCCP chunk in the file */
	uint32_t profile, profile_size;
} PngKnown;

/* Which color of the table, and which sample of a transparent pixel. See png-says.h for why these have no anything(). */
extern int any_png_color, any_png_sample;
#define PNG_COLOR ((uint32_t) any_png_color % 256)
#define PNG_KEY_PLACE ((uint32_t) any_png_sample % 3)
#define PNG_NUMBER(p, i) (16777216u * (p)[i] + 65536u * (p)[(i) + 1] + 256u * (p)[(i) + 2] + (p)[(i) + 3])

/* ---- The header ---- */

/* The depths for each type */
#define PNG_FITS(type, depth) ((depth) == 8 || ((depth) == 16 && (type) != 3) || (((type) == 0 || (type) == 3) && ((depth) == 1 || (depth) == 2 || (depth) == 4)))
#define PNG_TYPE(type) ((type) == 0 || (type) == 2 || (type) == 3 || (type) == 4 || (type) == 6)

/* The status for this header, or 0 */
static int
png_info_refuses_header(const uint8_t *data, uint32_t n)
{
	if (n != 13 || !PNG_TYPE(data[9]) || !PNG_FITS(data[9], data[8]))
		return 422;
	const uint32_t w = PNG_NUMBER(data, 0), h = PNG_NUMBER(data, 4);
	return w > MOST_SOURCE || h > MOST_SOURCE ? 413 : !w || !h ? 422 : 0;
}

/* How many colors have so many bits, if there can be a table for them */
static uint32_t
png_info_colors(uint32_t depth)
{
	return depth == 1 ? 2u : depth == 2 ? 4u : depth == 4 ? 16u : depth == 8 ? 256u : 0u;
}

static PngKnown
png_info_begin(const uint8_t *data)
{
	const uint32_t depth = data[8], type = data[9], entries = type == 0 && depth < 8 ? png_info_colors(depth) : 0u;
	const uint32_t level = PNG_COLOR * (depth == 1 ? 255u : depth == 2 ? 85u : 17u);
	return (PngKnown) { .at = 33, .w = PNG_NUMBER(data, 0), .h = PNG_NUMBER(data, 4), .depth = depth, .type = type,
		.interlaced = data[12] % 2, .alpha = type == 4 || type == 6 ? 1u : 0u, .entries = entries,
		.color = PNG_COLOR < entries ? 4278190080u + 65793u * level : 0u, .keyed = 0, .sample = 0,
		.gamma = 0, .known = 0, .moving = 0, .framed = 0, .profile = 0, .profile_size = 0 };
}

/* ---- The other chunks ---- */

#define PNG_NAME(a, b, c, d) (16777216u * (a) + 65536u * (b) + 256u * (c) + (d))
#define PNG_NAMED_PLTE PNG_NAME(80u, 76u, 84u, 69u)
#define PNG_NAMED_TRNS PNG_NAME(116u, 82u, 78u, 83u)
#define PNG_NAMED_ICCP PNG_NAME(105u, 67u, 67u, 80u)
#define PNG_NAMED_SRGB PNG_NAME(115u, 82u, 71u, 66u)
#define PNG_NAMED_GAMA PNG_NAME(103u, 65u, 77u, 65u)
#define PNG_NAMED_ACTL PNG_NAME(97u, 99u, 84u, 76u)
#define PNG_NAMED_FCTL PNG_NAME(102u, 99u, 84u, 76u)
#define PNG_NAMED_EXIF PNG_NAME(101u, 88u, 73u, 102u)
#define PNG_NAMED_IDAT PNG_NAME(73u, 68u, 65u, 84u)
#define PNG_NAMED_IEND PNG_NAME(73u, 69u, 78u, 68u)

/* An animation is something for another reader, unless its only frame is this picture. */
static int
png_info_refuses(uint32_t name, const uint8_t *data, uint32_t n)
{
	return name == PNG_NAMED_ACTL && (n != 8 || PNG_NUMBER(data, 0) != 1) ? 416 : 0;
}

/* How many colors a palette has */
static uint32_t
png_info_count(PngKnown now, uint32_t n)
{
	return n / 3 < png_info_colors(now.depth) ? n / 3 : png_info_colors(now.depth);
}

static uint32_t
png_info_palette(PngKnown now, const uint8_t *data, uint32_t n)
{
	return PNG_COLOR < png_info_count(now, n) ?
		4278190080u + 65536u * data[3 * PNG_COLOR] + 256u * data[3 * PNG_COLOR + 1] + data[3 * PNG_COLOR + 2] : 4278190080u;
}

/* Whether a tRNS chunk counts */
static int
png_info_hides(PngKnown now, uint32_t n)
{
	return !now.alpha && (now.type == 3 ? n != 0 : n == (now.type == 2 ? 6u : 2u));
}

/* The level of gray that these bits stand for */
static uint32_t
png_info_level(uint32_t depth, uint32_t bits)
{
	return depth == 1 ? bits % 2 : depth == 2 ? bits % 4 : bits % 16;
}

/* The color with its new alpha */
static uint32_t
png_info_hidden(PngKnown now, const uint8_t *data, uint32_t n)
{
	if (now.type == 3)
		return PNG_COLOR < n && PNG_COLOR < now.entries ? now.color % 16777216 + 16777216u * data[PNG_COLOR] : now.color;
	return now.entries && PNG_COLOR == png_info_level(now.depth, data[1]) ? now.color % 16777216 : now.color;
}

static uint32_t
png_info_key(PngKnown now, const uint8_t *data, uint32_t n)
{
	return PNG_KEY_PLACE < n / 2 ? (now.depth == 16 ? 256u * data[2 * PNG_KEY_PLACE] : 0u) + data[2 * PNG_KEY_PLACE + 1] : 0u;
}

static uint32_t
png_info_gamma(uint32_t gamma)
{
	return (gamma >= 1000 && gamma < 43182) || (gamma > 47847 && gamma <= 10000000) ? gamma : 0u;
}

static PngKnown
png_info_chunk(PngKnown now, uint32_t name, const uint8_t *data, uint32_t n)
{
	const int palette = name == PNG_NAMED_PLTE && now.type == 3, hides = name == PNG_NAMED_TRNS && png_info_hides(now, n);
	const int key = hides && now.type != 3 && !now.entries, profile = name == PNG_NAMED_ICCP && !now.profile_size;
	return (PngKnown) { .at = now.at + 12 + n, .w = now.w, .h = now.h, .depth = now.depth, .type = now.type,
		.interlaced = now.interlaced, .alpha = hides ? 1u : now.alpha, .entries = palette ? png_info_count(now, n) : now.entries,
		.color = palette ? png_info_palette(now, data, n) : hides ? png_info_hidden(now, data, n) : now.color,
		.keyed = key ? 1u : now.keyed, .sample = key ? png_info_key(now, data, n) : now.sample,
		.gamma = name == PNG_NAMED_GAMA && n == 4 ? png_info_gamma(PNG_NUMBER(data, 0)) : now.gamma,
		.known = name == PNG_NAMED_SRGB && n == 1 && data[0] <= 3 ? 1u : now.known,
		.moving = name == PNG_NAMED_ACTL ? 1u : now.moving, .framed = name == PNG_NAMED_FCTL ? 1u : now.framed,
		.profile = profile ? now.at + 8 : now.profile, .profile_size = profile ? n : now.profile_size };
}

/* ---- Color profiles ---- */

/* Where the compressed data of an iCCP chunk with n bytes begins if its first zero is at this place, or 0 */
static uint32_t
png_info_compressed(const uint8_t *data, uint32_t n, uint32_t name)
{
	return name && name < 80 && name + 2 < n && data[name + 1] == 0 ? name + 2 : 0u;
}

/* Is this the start of a profile for such samples? It has the first bytes, but at least 132 if there are so many. */
static int
png_info_profile(int color, const uint8_t *start, uint32_t had)
{
	if (had < 132)
		return 0;
	const uint32_t size = PNG_NUMBER(start, 0), space = PNG_NUMBER(start, 16), parts = PNG_NUMBER(start, 128);
	return had <= size && space == (color ? PNG_NAME(82u, 71u, 66u, 32u) : PNG_NAME(71u, 82u, 65u, 89u)) &&
		PNG_NUMBER(start, 36) == PNG_NAME(97u, 99u, 115u, 112u) && parts <= (size - 132) / 12;
}

/* png_orientation() at a chunk, if there are so many bytes from it to the end of the file: 2 for the orientation, 1 if nothing else
 * comes, or 0 if the next chunk follows */
static int
png_info_look(const uint8_t *chunk, uint32_t there)
{
	return there < 12 || PNG_NUMBER(chunk, 0) > there - 12 || PNG_NUMBER(chunk, 4) == PNG_NAMED_IEND ? 1 : PNG_NUMBER(chunk, 4) == PNG_NAMED_EXIF ? 2 : 0;
}

/* The status at a chunk from the first image data on, or -1 if the next one follows. `rows`: no row is missing. `broken`: the
 * compressed data has a mistake, or ends too early. */
static int
png_info_answer(const uint8_t *chunk, uint32_t there, uint32_t rows, uint32_t broken)
{
	return there < 12 || PNG_NUMBER(chunk, 0) > 33554432 || PNG_NUMBER(chunk, 0) > there - 12 ? 422 :
		PNG_NUMBER(chunk, 4) == PNG_NAMED_IDAT ? (broken ? 422 : -1) : !rows ? 422 : PNG_NUMBER(chunk, 4) == PNG_NAMED_IEND ? 0 : -1;
}

/* The status when the image data begins, or 0 */
static int
png_info_ends(PngKnown now)
{
	return now.type == 3 && !now.entries ? 422 : now.moving && !now.framed ? 416 : 0;
}
