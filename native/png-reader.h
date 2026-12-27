/* Decode a PNG file, at once or as it arrives. */
#pragma once
#include "codec.h"
#include "contracts.h"
#include "simd.h"
#include "zlib-reader.h"
#ifdef CBMC
#include "proofs/memory/png-says.h"
#endif

enum { PNG_MORE = 100 };
enum {
	PNG_SLACK = 16,                /* The kernels read and write this much behind a row. */
	PNG_PART = 65536,              /* how much to decompress at a time, besides the history */
	PNG_ROWS = 8,                  /* rows to pass to the resizer at a time without a canvas */
	PNG_AGAIN = 8192,              /* and how often the same one, at most */
};

/* In the order of what happens, because the promises name parts of it */
typedef struct PngReader {
	size_t pos, fed;               /* the current chunk, and how much of its data was read */
#ifdef CBMC
	/* Only for the proofs: what to say about the last chunk in front of the image data, or 0, and
	 * whether the compressed data has a mistake, or ends before the last row */
	int answer, broken;
#endif

	/* What the chunks in front of the image data say: */
	int w, h, depth, type;         /* the sides are those of the current pass later */
	int interlaced;
	int alpha;
	size_t profile, profile_size;  /* the data of the iCCP chunk in the file, if there is one */
	int gamma, known;              /* a gamma other than sRGB's, or 0, and whether there is an sRGB chunk */
	int moving, framed;            /* an animation with one frame, and a frame before the image data */
	int keyed;                     /* pixels with these samples are transparent */
	uint8_t key[8];                /* up to 6 bytes, and zeros */
	int entries;                   /* in the table of BGRA pixels, for a palette or few grays */
	uint32_t table[256];
#ifdef CBMC
	PngKnown knows;                /* Only for the proofs: the same, as png-info.h has it */
#endif

	/* What this means for the rows: */
	int orientation;
	int full_w, full_h;            /* the sides of the picture */
	int direct;                    /* 8-bit RGB or RGBA */
	int step;                      /* bytes per pixel, at least 1 */
	size_t stride, full_stride;    /* a row with its filter type */
	vec order, opaque;             /* from samples to BGRA */
	int ring;                      /* whether there is only room for some of them, */
	int resizing;                  /* because the resizer takes them as they arrive */

	/* The decompressed bytes. Those before `row` are only history. */
	const uint8_t *levels;         /* of all samples, for a gamma: see own_levels() */
	ZlibReader *z;
	uint8_t *window;
	size_t end;
	/* The canvas or a ring of rows, where the last of them is, and what is
	 * above the first one. The canvas can become the frame of the picture. */
	uint8_t *pixels, *zeros;
	size_t pixel_stride, last;
	uint8_t *lines;                /* the samples of two rows, unless direct */
	/* An interlaced picture, or only its even rows, and where the last one is */
	uint8_t *canvas;
	size_t canvas_last;

	/* The next row, what is decompressed, and the bytes of all rows from this
	 * one on */
	int pass;
	unsigned y;
	size_t row, out, left;
	/* Where the last row is in `pixels`, how many up to there nobody has taken yet, and how
	 * often the last one follows once more */
	unsigned newest, waiting, again;
#ifdef CBMC
	/* Only for the proofs: the same numbers, which only the steps in png-says.h change, and the
	 * value of byte number any_png_byte of the decompressed data */
	PngSteps said;
	uint8_t value;
	uint64_t stream;               /* The first byte of this chunk's data has this number in the stream. */
	uint32_t length;               /* what the chunk says, if a part of it was offered */
#endif
} PngReader;

/* ---- In promises ---- */

/* The bytes of n pixels, for each of the possible steps. In this way it isn't a
 * product of two variables, which would take the proofs very long. */
#define PNG_STEPS(r, n) ((r)->step == 1 ? (n) : (r)->step == 2 ? 2 * (n) : (r)->step == 3 ? 3 * (n) : \
	(r)->step == 4 ? 4 * (n) : (r)->step == 6 ? 6 * (n) : 8 * (n))
/* The size of a row, as it is from the first image data on: with a byte for
 * the filter in front of it. Pixels with less than a byte are looked up. Those of
 * the whole picture are the largest. */
#define PNG_ROW(r) ((r)->w >= 1 && (r)->w <= (r)->full_w && (r)->full_w <= 8192 && PNG_KIND(r) && \
	(r)->stride == PNG_STRIDE(r, (r)->w) && (r)->full_stride == PNG_STRIDE(r, (r)->full_w))
#define PNG_KIND(r) ((r)->entries >= 0 && (r)->entries <= 256 && ( \
	(r)->direct ? (r)->depth == 8 && ((r)->step == 3 || (r)->step == 4) && !(r)->entries : \
	(r)->entries ? (r)->step == 1 && (PNG_BITS(r) || (r)->depth == 8) : \
	(r)->depth == 8 ? (r)->step >= 1 && (r)->step <= 4 : \
	(r)->depth == 16 && ((r)->type & 2 ? (r)->step == 6 || (r)->step == 8 : (r)->step == 2 || (r)->step == 4)))
#define PNG_STRIDE(r, n) (1 + (size_t) (PNG_BITS(r) ? (((r)->depth == 1 ? (n) : (r)->depth == 2 ? 2 * (n) : 4 * (n)) + 7) / 8 : PNG_STEPS(r, n)))
#define PNG_BITS(r) ((r)->depth == 1 || (r)->depth == 2 || (r)->depth == 4)
/* The table for a gamma has a level for each sample. */
#define PNG_LEVELS(r) ((r)->levels == NULL || object((r)->levels, PNG_LEVEL_COUNT(r)))
#define PNG_LEVEL_COUNT(r) ((r)->depth == 16 ? 65536 : 256)
/* A key has the size of a pixel, and pixels with alpha have none. */
#define PNG_KEY(r) (!(r)->keyed || (!(r)->entries && (r)->type != 4 && (r)->type != 6 && (r)->step <= 6))
#define PNG_PIXELS(r) ((r)->last <= 1 << 28 && object((r)->pixels, (r)->last + 4 * (r)->full_w + PNG_SLACK))

/* Before the first image data there is nothing but what the chunks say. The
 * first one has the sides, the type (gray, RGB, palette, gray with alpha or
 * RGBA) and the depth. Only few grays and palettes need a table. */
#define PNG_NOTHING(r) (NO_ROWS(r) && (r)->row == 0 && (r)->out == 0 && (r)->y == 0 && (r)->fed == 0 && !(r)->broken && PNG_INFO(r))
#define NO_ROWS(r) (points((r)->levels, NULL) && points((r)->z, NULL) && points((r)->window, NULL) && points((r)->zeros, NULL) && points((r)->lines, NULL) && points((r)->pixels, NULL) && points((r)->canvas, NULL))
#define PNG_INFO(r) ((r)->pos >= 8 && (r)->pos <= 1 << 28 && PNG_PROFILE(r, (r)->pos) && \
	((r)->pos == 8 ? !(r)->entries && !(r)->keyed && !(r)->gamma : PNG_HEADER(r)))
/* All of this is what the chunks in front of `pos` say. Once the rows begin, some of it changes. */
#define PNG_TOLD(r) ((r)->pos == 8 ? PNG_BARE(r) : PNG_KNOWN(r) && (r)->knows.at == (r)->pos)
#define PNG_BARE(r) (!(r)->known && !(r)->moving && !(r)->framed && !(r)->profile && !(r)->profile_size)
/* Any color of the table, and any sample of the transparent pixel. Colors that no
 * index can have don't matter. */
#define PNG_KNOWN(r) ((uint32_t) (r)->w == (r)->knows.w && (uint32_t) (r)->h == (r)->knows.h && (uint32_t) (r)->depth == (r)->knows.depth && \
	(uint32_t) (r)->type == (r)->knows.type && (uint32_t) (r)->interlaced == (r)->knows.interlaced && \
	(uint32_t) (r)->alpha == (r)->knows.alpha && (uint32_t) (r)->entries == (r)->knows.entries && PNG_COLORED(r) && \
	(uint32_t) (r)->keyed == (r)->knows.keyed && (!(r)->keyed || PNG_KEY_PLACE >= ((r)->type == 2 ? 3u : 1u) || PNG_KEYED(r) == (r)->knows.sample) && \
	(uint32_t) (r)->gamma == (r)->knows.gamma && (uint32_t) (r)->known == (r)->knows.known && (r)->knows.known <= 1 && \
	(uint32_t) (r)->moving == (r)->knows.moving && (uint32_t) (r)->framed == (r)->knows.framed && \
	(r)->profile == (r)->knows.profile && (r)->profile_size == (r)->knows.profile_size)
#define PNG_COLORED(r) (!(r)->entries || PNG_COLOR >= 1u << (r)->depth || (r)->table[PNG_COLOR] == (r)->knows.color)
#define PNG_KEYED(r) ((r)->depth == 16 ? 256u * (r)->key[2 * PNG_KEY_PLACE] + (r)->key[2 * PNG_KEY_PLACE + 1] : (r)->key[PNG_KEY_PLACE])
#define PNG_PROFILE(r, end) ((r)->profile <= (end) && (r)->profile_size <= (end) - (r)->profile)
#define PNG_HEADER(r) ((!(r)->gamma || (r)->gamma >= 1000) && (r)->w >= 1 && (r)->w <= 8192 && (r)->h >= 1 && (r)->h <= 8192 && ( \
	(r)->type == 0 ? PNG_BITS(r) ? (r)->entries == 1 << (r)->depth && !(r)->keyed : PNG_BYTES(r) : \
	(r)->type == 2 ? PNG_BYTES(r) : \
	(r)->type == 3 ? (PNG_BITS(r) || (r)->depth == 8) && (r)->entries >= 0 && (r)->entries <= 1 << (r)->depth && !(r)->keyed : \
	((r)->type == 4 || (r)->type == 6) && (r)->alpha && !(r)->keyed && PNG_BYTES(r)))
#define PNG_BYTES(r) (((r)->depth == 8 || (r)->depth == 16) && !(r)->entries)

/* From then on there are the decompressed bytes and the rows. These are lists of
 * conditions for needs(), gives() or keeps(), which only count when `when` is
 * true. A pointer that depends on something needs a condition of its own, as
 * contracts.h explains. */
#define PNG_STARTED(needs, r, when) \
	needs(!(when) || PNG_ROW(r)) \
	needs(!(when) || PNG_KEY(r)) \
	needs(!(when) || PNG_LEVELS(r)) \
	needs(!(when) || (ZLIB_READER((r)->z) && PNG_WRITTEN(r))) \
	needs(!(when) || ((r)->end <= 1 << 18 && object((r)->window, (r)->end + ZLIB_SLACK))) \
	needs(!(when) || PNG_FILLED(r)) \
	needs(!(when) || (PNG_STREAM(r) && PNG_DELIVERED(r))) \
	needs(!(when) || (PNG_LINES(r) && PNG_BLANK(r))) \
	needs(!(when) || (r)->pixels == NULL || PNG_PIXELS(r)) \
	PNG_CANVAS(needs, r, when)
/* Interlaced pictures have a canvas. The others have only the last pass. */
#define PNG_ON_CANVAS(r) ((r)->canvas_last <= 1 << 28 && object((r)->canvas, (r)->canvas_last + 4 * (r)->full_w + PNG_SLACK))
#define PNG_CANVAS(needs, r, when) \
	needs(!(when) || (r)->pixels == NULL || ((r)->interlaced ? PNG_LARGE(r) && PNG_ON_CANVAS(r) : points((r)->canvas, NULL))) \
	needs(!(when) || ((r)->pass >= 0 && (r)->pass <= 6 && (r)->full_h >= 1 && (r)->full_h <= 8192))
/* The window has the row that is still incomplete, and either everything
 * behind that or the history and room for more. */
#define PNG_WINDOW(r) ((r)->end <= 1 << 18 && object((r)->window, (r)->end + ZLIB_SLACK) && PNG_FILLED(r))
#define PNG_FILLED(r) ((r)->row <= (r)->out && (r)->out <= (r)->end + ZLIB_OVER && \
	(r)->left <= 1 << 30 && (r)->out - (r)->row <= (r)->left + ZLIB_OVER && \
	(PNG_LARGE(r) || (r)->row + (r)->left <= (r)->end) && PNG_WAITING(r) && PNG_SAYS(r))
/* The reader is where the last step has left it. */
#define PNG_SAYS(r) ((r)->said.pass == (uint32_t) (r)->pass && (r)->said.left == (r)->left && (r)->said.stride == (r)->stride && \
	(r)->said.row == (r)->row && (r)->said.out == (r)->out && (r)->said.y == (r)->y && \
	(r)->said.newest == (r)->newest && (r)->said.waiting == (r)->waiting && (r)->said.again == (r)->again)
/* If the window has the byte that a proof follows, it's in its place, as in png_says_holds(). This can be
 * any one, so all of them are there. See Window.Tracks in Spec/PngWindow.lean. */
#define PNG_SOUGHT(r) ((uint32_t) any_png_byte - (r)->said.gone)
#define PNG_STREAM(r) (PNG_SOUGHT(r) >= (r)->out || (r)->window[PNG_SOUGHT(r)] == (r)->value)
/* The window ends where the decompressor has stopped, and has the history that this needs: ZLIB_DUTY. */
#define PNG_WRITTEN(r) ((uint32_t) (r)->z->told.written == (r)->said.gone + (r)->out && (r)->out <= (r)->z->told.written && \
	((r)->out == (r)->z->told.written || (r)->out >= ZLIB_HISTORY) && PNG_NEEDED(r))
/* A pass has at most 2^30 bytes. So this number can't overflow: it has the bytes of the rows so far, and those that the
 * decompressor has given in advance. */
#define PNG_NEEDED(r) ((r)->z->told.written <= 8ull << 30 && (r)->z->told.written + (r)->left + ((uint64_t) (6u - (uint32_t) (r)->pass) << 30) <= (7ull << 30) + ((r)->out - (r)->row))
/* The decompressor has all of the stream up to `fed`, */
#define PNG_FED_UP_TO(r) ((r)->z->waits && (r)->z->told.arrived == (r)->stream + (r)->fed)
/* or it is in the middle of a part, which begins there and ends with the bytes that are `there` of this chunk. */
#define PNG_IN_PART(r, there) (PNG_FED_UP_TO(r) || (!(r)->z->waits && (r)->fed < (there) && (r)->z->size == (there) - (r)->fed && \
	(r)->z->told.arrived == (r)->stream + (there)))
/* Between two pieces of a file. When all rows are there, the rest of the stream doesn't matter. */
#define PNG_ALL_FED(r) (!(r)->broken && ((r)->left < (r)->stride || PNG_FED_UP_TO(r)))
/* While the ring is emptied, the reader can be in the middle of a part. */
#define PNG_OFFERED(r, src, len) (PNG_FED_UP_TO(r) || (CLOSED(chunk_say, PNG_NAMED(r, src, len)) && PNG_IN_PART(r, PNG_THERE(r, len))))
#define PNG_NAMED(r, src, len) ((r)->pos + 12 <= (len) && PNG_IS_DATA((src) + (r)->pos) && (r)->length == PNG_LENGTH((src) + (r)->pos))
#define PNG_THERE(r, len) ((r)->length < (len) - (r)->pos - 8 ? (r)->length : (len) - (r)->pos - 8)
/* The window has stayed where it was. */
#define PNG_STAYS(r, old) ((r)->said.gone == old((r)->said.gone))
/* There are zeros above the first row. The same line tells whether a filter adds anything. */
#define PNG_BLANK(r) ((uint32_t) any_png_place >= 4u * (r)->full_w || !(r)->zeros[any_png_place])
/* On a canvas, no row leaves its place. The counter can't overflow: a row has more than one byte, so the sum with
 * the bytes that are left never grows. */
#define PNG_WAITING(r) ((r)->again <= PNG_AGAIN && (!(r)->ring ? !(r)->again && (r)->waiting + (uint64_t) (r)->left <= 1u << 31 : \
	((r)->newest < PNG_ROWS && (r)->waiting <= (r)->newest + 1)))
/* Ring.roomFor in Spec/PngRing.lean. A copy must be delivered before
 * opening another slot. Only an empty ring can start again at the front. */
#define PNG_ROOM_FOR(r, n) (!(r)->again && ((n) == 1 || ((n) == 2 && (r)->direct)) && \
	(!(r)->ring || !(r)->waiting || (r)->newest < PNG_ROWS - (n)))
#define PNG_ROOM_FOR_FOUR(r) (!(r)->again && (r)->direct && (!(r)->ring || !(r)->waiting || (r)->newest < PNG_ROWS - 4))
/* Some rows are done since the start of a call or of a loop, or everything is as it was then.
 * If the ring is full from the start, somebody has to take its rows. */
#define PNG_GOES_ON(r, old) ((r)->left < old((r)->left) || \
	((r)->left == old((r)->left) && (r)->waiting == old((r)->waiting) && (r)->again == old((r)->again)))
#define PNG_FULL(r) ((r)->ring && ((r)->left < before((r)->left) || \
	((r)->left == before((r)->left) && (before((r)->waiting) || before((r)->again)))))
/* Without room or data for another row, everything stays as it was. */
#define PNG_IDLE(r, old) (old((r)->left) >= (r)->stride || \
	((r)->left == old((r)->left) && (r)->waiting == old((r)->waiting) && (r)->again == old((r)->again)))
/* Between two calls, nothing waits in the ring behind the last row of a pass, and the next pass has
 * begun. So without rows that are left, all of them are where they belong: Machine.finished in
 * Spec/PngReading.lean. */
#define PNG_DELIVERED(r) (!(r)->ring || (r)->left || (!(r)->waiting && !(r)->again && (!(r)->interlaced || (r)->pass == 6)))
#define PNG_LARGE(r) ((r)->end >= (r)->full_stride + PNG_PART && (r)->end >= ZLIB_HISTORY + PNG_PART)
#define PNG_LINES(r) (object((r)->zeros, 4 * (r)->full_w + PNG_SLACK) && \
	((r)->direct ? (r)->lines == NULL : object((r)->lines, 2 * ((r)->full_stride + PNG_SLACK))))
/* What each part of the image data changes, unless `lines` is NULL also that, and
 * what is true again behind it */
#define PNG_CHANGES(r) bytes(&(r)->y, sizeof(PngReader) - offsetof(PngReader, y)), ZLIB_CALL_CHANGES((r)->z), whole((r)->window), whole((r)->pixels) ALSO(chunk_say)
/* and what the next pass changes, unless there is no canvas also that */
#define PNG_PASS_CHANGES(r) (r)->w, (r)->h, (r)->stride, (r)->pass, (r)->said
#define PNG_STATE(needs, r, when) \
	needs(!(when) || (PNG_ROW(r) && (r)->pass >= 0 && (r)->pass <= 6)) \
	needs(!(when) || PNG_FILLED(r)) \
	needs(!(when) || (PNG_STREAM(r) && PNG_DELIVERED(r))) \
	needs(!(when) || (ZLIB_STATE((r)->z) && PNG_WRITTEN(r)))

/* What becomes of the rows: there are all of them, in `pixels` or on the canvas. If the
 * resizer takes them, the frame exists already. */
#define PNG_RESULT(needs, r, img, when) \
	needs(!(when) || (PNG_PLACES(r) && ((r)->resizing || PNG_SIZES(r, img)) && (img)->scratch == NULL)) \
	needs(!(when) || ((r)->resizing ? FRAME(img) : SIDES(img) && (img)->frame == NULL && (img)->filter == NULL)) \
	PNG_FILTER(needs, (img)->filter, (when) && (r)->resizing) \
	needs(!(when) || !(r)->resizing || ((r)->ring && (img)->filter->w == (r)->full_w && PRODUCT((img)->filter->out_w, (img)->filter->out_h) == RESULT_PIXELS(img)))
/* The resizer accepts these sizes, because the result isn't larger than the picture. */
#define PNG_SIZES(r, img) (!(img)->pad_x && !(img)->pad_y && (img)->width <= (r)->full_w && (img)->height <= (r)->full_h && \
	(r)->orientation >= 0 && (r)->orientation <= 8)
#define PNG_FILTER(needs, f, when) needs(!(when) || FILTER(f))
/* Only ring slots include the padding. An interlaced picture has a
 * separate canvas, with only the even rows when it goes to the resizer. */
#define PNG_PLACES(r) ((r)->full_w >= 1 && (r)->full_w <= 8192 && (r)->full_h >= 1 && (r)->full_h <= 8192 && \
	(r)->ring == ((r)->resizing || (r)->interlaced) && \
	((r)->ring ? (r)->pixel_stride == 4 * (r)->full_w + PNG_SLACK && (r)->last == PRODUCT(PNG_ROWS - 1, (r)->pixel_stride) : \
		(r)->pixel_stride == 4 * (r)->full_w && PNG_ALL_ROWS(r, (r)->last)) && \
	(!(r)->interlaced || (r)->canvas_last == PRODUCT(((r)->resizing ? ((r)->full_h + 1) / 2 : (r)->full_h) - 1, 4 * (r)->full_w)))
#define PNG_RING(r) ((r)->full_w >= 1 && (r)->full_w <= 8192 && (r)->full_h >= 1 && (r)->full_h <= 8192 && \
	(r)->pass >= 0 && (r)->pass <= 6 && (r)->pixel_stride == 4 * (r)->full_w + PNG_SLACK && (r)->last == PRODUCT(PNG_ROWS - 1, (r)->pixel_stride))
#define PNG_ALL_ROWS(r, last) ((last) == PRODUCT((r)->full_h - 1, 4 * (r)->full_w))
#define IMAGE_EMPTY(img) ((img)->scratch == NULL && (img)->frame == NULL && (img)->filter == NULL)

/* A finished canvas is the frame, or it is in img->scratch while the frame has
 * other sides. */
#define PNG_FINISHED(gives, r, img, status, when) \
	gives(!(when) || (img)->scratch != NULL || (!(status) && points((img)->filter, NULL) && SIDES(img) && \
		RESULT_PIXELS(img) >= 1 && RESULT_PIXELS(img) <= 1 << 26 && 4 * RESULT_PIXELS(img) <= (r)->last + 4 * (r)->full_w)) \
	gives(!(when) || (img)->scratch == NULL || ANY_FILTER((img)->filter)) \
	gives(!(when) || (img)->scratch == NULL || ((status) ? points((img)->frame, NULL) : FRAME(img)))

/* Until then, nothing goes anywhere else, */
#define PNG_KEPT(gives, r, img, when) \
	gives(!(when) || ((r)->pixels ? points((r)->pixels, before((r)->pixels)) && IMAGE_EMPTY(img) && SIDES(img) && PNG_SIZES(r, img) : points((r)->pixels, NULL))) \
	gives(!(when) || (r)->last == ((r)->pixels == NULL && (r)->interlaced ? (r)->canvas_last : before((r)->last))) \
	gives(!(when) || (r)->pixels == NULL || points((r)->canvas, before((r)->canvas))) \
	gives(!(when) || (r)->pixels != NULL || (r)->interlaced || points((r)->canvas, before((r)->canvas))) \
	gives(!(when) || (r)->pixels != NULL || !(r)->interlaced || points((r)->canvas, before((r)->pixels)))
/* and then it's what was `pixels` or the canvas. */
#define PNG_GIVEN(gives, r, img, when) \
	gives(!(when) || (r)->interlaced || (img)->scratch == NULL || points((img)->scratch, before((r)->pixels))) \
	gives(!(when) || (r)->interlaced || (img)->scratch != NULL || points((img)->frame, before((r)->pixels))) \
	gives(!(when) || !(r)->interlaced || (img)->scratch == NULL || points((img)->scratch, before((r)->canvas))) \
	gives(!(when) || !(r)->interlaced || (img)->scratch != NULL || points((img)->frame, before((r)->canvas)))

/* Why a picture is too large. docs/api.md says the same. The largest ones are only for small results. */
#define PNG_TOO_LARGE(r, img) (SIZE_TOO_LARGE(img, (r)->full_w, (r)->full_h, MOST_PNG_PIXELS) || ((r)->full_w * (r)->full_h > MOST_PIXELS && \
	((r)->interlaced || (r)->orientation > 1 || (r)->full_w > 4096 || (r)->full_h > 4096 || (img)->width > 1024 || (img)->height > 1024)))

/* No image data has arrived before a call of png_reader_push(). Its proof looks
 * at both cases one after the other, and then this is just 1 or 0. */
#ifdef PNG_FIRST
#define PNG_WAS_FIRST PNG_FIRST
#else
#define PNG_FIRST (r->z == NULL)
#define PNG_WAS_FIRST (before(r->z) == NULL)
#endif

/* Its memory at any time */
#define PNG_OWNED(r) (((r)->z == NULL || (object((r)->z, sizeof(ZlibReader)) && object((r)->z->kept, ZLIB_KEPT + ZLIB_STEP))) && \
	OWNED((r)->window) && OWNED((r)->zeros) && OWNED((r)->lines) && OWNED((r)->pixels) && OWNED((r)->canvas))

/* What each step changes: the chunks in front of the image data, */
#define PNG_INFO_CHANGES(r) PNG_PART_OF(r, w, orientation)
#define PNG_PART_OF(r, first, next) bytes(&(r)->first, offsetof(PngReader, next) - offsetof(PngReader, first))
/* the decision about the rows, */
#define PNG_PLAN(r, img) (r)->gamma, PNG_PART_OF(r, orientation, levels), \
	(img)->transpose, (img)->source_w, (img)->source_h, (img)->resized, (img)->width, (img)->height
/* the memory for them, */
#define PNG_BEGINS(r) bytes(&(r)->levels, sizeof(PngReader) - offsetof(PngReader, levels)), bytes((r)->table, sizeof((r)->table))
/* and the frame from a complete canvas */
#define PNG_ENDS(r, img) pointer((r)->pixels), pointer((r)->canvas), (r)->last, pointer((img)->scratch), pointer((img)->frame), pointer((img)->filter), \
	(img)->width, (img)->height, (img)->kernel

/* All readers share the table for a gamma. Only png-reader.c can see and change it, so
 * only its own proofs need to know that. */
#ifndef PNG_SHARED
#define PNG_SHARED
#endif

/* Only png-reader.c knows what its proof says about a profile. */
#ifndef PROFILE_SAYS
#define PROFILE_SAYS
#define PROFILE_TOLD(gives, status, img, type, gamma, before)
#endif

/* ---- Functions ---- */

/* Read an iCCP chunk. A profile takes precedence over the gamma even if
 * it is too large for the result or describes gray samples. */
int png_read_profile(Image *img, int type, const uint8_t *data, size_t n, int *gamma)
PROMISE(
	needs(object(img, sizeof(Image)) && PROFILE(img->profile))
	needs(n <= ZLIB_MOST && object(data, n) && object(gamma, sizeof(*gamma)))
	writes(*gamma, img->profile, heap PROFILE_SAYS)
	gives(PROFILE_THEN(img->profile) && (!*gamma || *gamma == before(*gamma)))
	gives(returned == 0 || (returned == 413 && heap_can_fail))
	PROFILE_TOLD(gives, returned, img, type, gamma, before)
);

PngReader *png_reader_new(void)
PROMISE(
	writes(heap)
	gives(returned == NULL || (object(returned, sizeof(PngReader)) && PNG_NOTHING(returned) && PNG_TOLD(returned)))
	gives(returned == NULL || returned->pos == 8)
	gives(returned != NULL || heap_can_fail)
);
void png_reader_free(PngReader *r)
PROMISE(
	needs(r == NULL || (object(r, sizeof(PngReader)) && PNG_OWNED(r)))
	writes(heap; r != NULL: pointer(r->levels), pointer(r->z), pointer(r->window), pointer(r->zeros), pointer(r->lines), pointer(r->pixels), pointer(r->canvas))
	frees(r != NULL: r, r->window, r->zeros, r->lines, r->pixels, r->canvas; r != NULL && r->z != NULL: r->z, r->z->kept)
);

/* Continue with what was added to img->src since the last time. It has to
 * start with the signature. whole: there won't be more. Returns 0 once
 * img->frame is complete, PNG_MORE if it isn't, or
 * - 413 if it is too large
 * - 415 for an orientation which comes behind the image data. This is only for
 *   parts of a file. Give it the whole file then.
 * - 416 for an animation
 * - 422 if it is damaged.
 * This is the last call then, unless it is PNG_MORE.
 *
 * Proof: cases PNG_FIRST */
int png_reader_push(PngReader *r, Image *img, int whole)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->pos <= 1 << 28)
	needs(object(img, sizeof(Image)) && img->len <= 1 << 28 && object(img->src, img->len))
	needs(PNG_FIRST ? PNG_NOTHING(r) && PNG_TOLD(r) && IMAGE_EMPTY(img) : r->z != NULL && r->pixels != NULL)
	needs(!PNG_FIRST || (PROFILE(img->profile) && !img->pad_x && !img->pad_y))
	PNG_STARTED(needs, r, !PNG_FIRST)
	needs(PNG_FIRST || PNG_ALL_FED(r))
	PNG_RESULT(needs, r, img, !PNG_FIRST)
	writes(PNG_SHARED)
	writes(r->pos, r->fed, r->broken, r->answer, heap;
		PNG_FIRST: PNG_INFO_CHANGES(r), img->profile, PNG_PLAN(r, img), PNG_BEGINS(r) PROFILE_SAYS;
		PNG_FIRST || !r->resizing: PNG_ENDS(r, img);
		!PNG_FIRST: PNG_CHANGES(r), PNG_PASS_CHANGES(r); IF_ANY(r->lines); IF_ANY(r->canvas); IF_ANY(img->frame); FILTER_PARTS(1, img->filter))
	gives(r->pos <= 1 << 28)
	gives(returned || r->left < r->stride)
	gives(r->z != NULL || (returned && PNG_NOTHING(r) && IMAGE_EMPTY(img)))
	gives(returned != PNG_MORE || r->z != NULL || PNG_TOLD(r))
	gives(!PNG_WAS_FIRST || PROFILE_THEN(img->profile))
	gives(before(r->pos) != 8 || returned != 413 || heap_can_fail || PNG_TOO_MANY(img))
	/* Once there was image data, and until the canvas is finished, it can go on. */
	PNG_STARTED(gives, r, PNG_WAS_FIRST && r->z != NULL)
	PNG_RESULT(gives, r, img, PNG_WAS_FIRST && r->z != NULL && r->pixels != NULL)
	PNG_STATE(gives, r, !PNG_WAS_FIRST)
	gives(returned != PNG_MORE || r->z == NULL || PNG_ALL_FED(r))
	gives(PNG_WAS_FIRST || !r->resizing || FILTER_STATE(img->filter))
	PNG_KEPT(gives, r, img, !PNG_WAS_FIRST && !r->resizing)
	gives(r->z == NULL || (r->pixels != NULL ? returned || r->resizing : returned != PNG_MORE))
	PNG_FINISHED(gives, r, img, returned, r->z != NULL && r->pixels == NULL)
	PNG_GIVEN(gives, r, img, !PNG_WAS_FIRST && r->pixels == NULL)
	gives(!PNG_WAS_FIRST || r->z == NULL || r->pixels != NULL || img->scratch == NULL || object(img->scratch, 1))
	gives(!PNG_WAS_FIRST || r->z == NULL || r->pixels != NULL || img->scratch != NULL || FRAME(img))
	gives(!PNG_WAS_FIRST || r->z == NULL || r->pixels != NULL || OWNED(r->canvas))
);

/* How many rows are complete */
int png_reader_rows(const PngReader *r)
PROMISE(needs(object(r, sizeof(PngReader))) writes());
