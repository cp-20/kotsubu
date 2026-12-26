/* Decode JPEG files, at once or as they arrive. Those with Huffman coding, samples of eight
 * bits and usual sampling factors are fast. jpeg-rare.h has what others need. */
#pragma once
#include "codec.h"
#include "contracts.h"
#ifdef KNOWS_JPEG_READER
#include "jpeg-data.h"
#include "jpeg-types.h"
#include "planes.h"
#endif

/* Instead of a status: more of the file is necessary, or all of it at once */
enum { JPEG_MORE = 100, JPEG_WHOLE = 101 };

/* In promises: what a reader changes in the picture when the first scan begins, */
#define PICTURE_BEGINS(img) (img)->transpose, (img)->source_w, (img)->source_h, FIELDS(img, resized, pad_y), (img)->profile, RESULT_START(img)
#define RESULT_START(img) pointer((img)->frame), pointer((img)->planes), pointer((img)->filter)
/* and what it changes in the resizer from then on */
#define FILTER_PARTS(when, f) when && (f) != NULL: FIELDS(f, fed, changed); \
	when && (f) != NULL && (f)->line != NULL: whole((f)->line); when && (f) != NULL && (f)->held != NULL: whole((f)->held); \
	when && (f) != NULL && (f)->sums != NULL: whole((f)->sums); when && (f) != NULL && (f)->wide != NULL: whole((f)->wide); \
	when && (f) != NULL && (f)->kept != NULL: whole((f)->kept)

/* What the picture has from the first scan on: a frame, or planes instead of it */
#define JPEG_RESULT(needs, img, when) \
	needs(!(when) || ((img)->planes == NULL ? missing((img)->planes) : PLANES(img))) \
	needs(!(when) || ((img)->planes == NULL ? FRAME(img) : missing((img)->frame))) \
	needs(!(when) || (img)->planes == NULL || missing((img)->filter)) \
	needs(!(when) || (img)->planes != NULL || (img)->filter == NULL || FILTER_OF(img))

/* ---- What a reader knows ---- */

#ifdef KNOWS_JPEG_READER

enum {
	MOST_PARTS = 10, MOST_SCANS = 128,
	RING = 8,                      /* rows to pass to the resizer at a time */
	SAMPLE_SPAN = 12,              /* each possible sampling factor divides this */
};

/* What changes together is side by side in these structures. So promises can
 * name all of it at once, see FIELDS. */
typedef struct {
	int id, h, v, table;           /* sampling factors, and which quantization */
	int size;                      /* of a block in samples */
	int scale;                     /* the binary logarithm of that */
	int across, down;              /* blocks with a part of the picture */
	int width, height;             /* samples with a part of the picture */
	int stride;                    /* blocks from a row to the next */
	int horizontal, vertical;      /* samples in SAMPLE_SPAN pixels, across and down */
	int room;                      /* for planes: rows of samples in memory */
	/* The coefficients of the rows of MCUs from `base` on: the size of a row of
	 * blocks, and where the first one is. In progressive files, each is
	 * followed by which ones are not zero, except for the first of a block. */
	size_t row_bytes, begin;
	/* Where the first row of its samples is, and the bytes from each to the
	 * next. For pixels, that row is the one above the current MCUs. */
	size_t sample_begin, sample_stride;
	int16_t quant[64];
	int8_t precision[64];          /* bits that are still missing, or -1 for all */
	unsigned seen;                 /* the first scan with it, or 0 */
	int shift;                     /* of lossless samples: missing bits */
} Component;

/* A block of an MCU in the current scan */
typedef struct {
	uint8_t component, scale;
	uint8_t step;                  /* blocks from an MCU to the next */
	uint8_t x, y;                  /* its place in an MCU */
	uint8_t blocks;                /* from this one to the next component */
	uint8_t dc, ac;                /* which of the codes it has, */
	uint8_t slot;                  /* and which of the shared tables */
	int stride;                    /* see Component */
	size_t row, row_bytes;         /* the current row of blocks */
} Part;

/* How likely each decision of arithmetic coding is, and what a decoder knows between two of
 * them: the registers C and A of T.81, D.2, and how many bits of C are behind A */
typedef struct {
	uint32_t code, range;
	int spare;
	uint8_t change[4];             /* of each component: how much its last average changed */
	uint8_t least[4], most[4], low[4];  /* L, U and Kx from the file (F.1.4.4), by table */
	uint8_t averages[4][64], others[4][256];
} Arithmetic;

/* Those in front of the current row can be read with the fast functions. */
enum Coding { USUAL_CODES, PLAIN_CODES, ARITHMETIC_CODES, LOSSLESS_CODES };

/* A scan, and how far it has been read */
typedef struct {
	unsigned number;               /* in the file, from 1 on */
	int coding;                    /* one of those */
	int predictor;                 /* of lossless files, from 1 to 7 */
	int parts;
	int first, last, high, low;    /* its coefficients and their bits */
	int shift;                     /* of lossless samples: missing bits */
	int averages;                  /* only these are needed: use average_row() */
	int mixed;                     /* it needs mixed_first_row() */
	int across, down;              /* its MCUs */
	int interval;                  /* MCUs between restart markers, or 0 */
	unsigned tables;               /* which are the shared ones */
	/* The codes for it, and the memory for coefficients. Like that for its
	 * bytes, they are only known while the scan is being read. */
	const Codes *codes;            /* MOST_CODES */
	uint8_t *coefficients;         /* of all components */
	size_t room;                   /* so many bytes */

	/* This changes with each row. */
	Part part[MOST_PARTS];
	uint32_t last_dc[4];           /* the sums of differences for each component */
	int x, y;                      /* the next MCU */
	int left;                      /* MCUs up to the next restart marker */
	int lanes;                     /* use lane_rows() */
	int lane_loss;                 /* how much longer that took, see lanes_loss() */
	unsigned ends;                 /* blocks without further coefficients */
	int fresh;                     /* nothing was read since the last restart marker */
	Arithmetic arithmetic;
	size_t pos;                    /* its next byte in the file */
	Bits bits;
} Scan;

typedef struct JpegReader {
	int plain;                     /* only for rows of samples, see jpeg_samples_start() */
	/* The frame */
	int w, h, components, progressive;
	int depth;                     /* bits of a sample */
	int arithmetic, lossless;
	int deep;                      /* 1 if samples are numbers with 16 bits, see jpeg-rare.h */
	int most_h, most_v;
	Component component[4];

	/* What start_picture() makes of it */
	enum { YCC, RGB, CMYK, YCCK } space;
	int exact;                     /* no bits can be left out */
	int band;                      /* rows of MCUs in memory */
	int across, down;              /* MCUs of the picture */
	int lines;                     /* rows of pixels in one of them */
	int out_w, out_h;
	int behind;                    /* a row needs samples from the next MCU */
	int started;                   /* the first scan */
	int buffered;                  /* there are several scans */
	int looked_ahead;              /* look_ahead() has seen all of them */
	int most_kept;                 /* room for so many, see below */
	size_t memory;                 /* for coefficients */
	uint8_t unused[MOST_SCANS];    /* progressive scans that change nothing */
	size_t ends_at[MOST_SCANS];    /* the markers behind the scans, if they are known */

	/* This changes with each segment and each scan. */
	size_t pos;                    /* the next segment */
	int quant_known;
	uint16_t quant[4][64];
	int interval;                  /* MCUs between restart markers, or 0 */
	uint8_t least[4], most[4], low[4];  /* see Arithmetic */
	int jfif;
	int adobe;                     /* the transform of its programs, and 1 */
	JpegData data;                 /* the orientation and the color profile */
	int late_adobe;                /* the same behind the first scan */
	unsigned late_profiles;
	unsigned scans;
	int behind_scan;               /* the last segment was one */
	size_t first_data;             /* of the first scan */
	int scanning, skipping;        /* the current scan */
	int keeping;                   /* so many are kept */
	int base;                      /* the first row of MCUs in memory */

	/* This changes with each row of the result. */
	int row;                       /* the next row of MCUs to become a part of it */
	int rows;                      /* so many are complete */
	int filled;                    /* for samples: these rows can be read */
	int first_row[3];              /* for planes: the first row of samples in memory */

	/* The current scan */
	Scan *scan;
	Codes *codes;                  /* MOST_CODES */
	uint8_t *input;                /* INPUT_ROOM */
	/* All else is there from the first scan on, and stays where it is. */
	uint8_t *coefficients;         /* of all components */
	size_t room;                   /* so many bytes */
	uint8_t *samples;              /* of all components */
	size_t sample_room;            /* so many bytes */
	uint8_t *wide;                 /* a row of each color at full width */
	size_t wide_stride;
	int16_t *sums;                 /* the same number of them */
	uint8_t *pixels;               /* RING rows for the resizer */
	size_t pixel_stride;
	Plane *plane[3];               /* if the result has planes */
	/* The coefficients of large files with several scans don't fit in memory.
	 * Then all scans are read side by side, for some rows at a time. Each has
	 * its own codes and input. */
	Scan *kept;
	Codes *kept_codes;
	uint8_t *kept_input;
	uint8_t *lane_memory[3];       /* see lanes_bytes() */
	size_t lane_size[3];           /* so many bytes */
} JpegReader;

/* ---- In promises ----
 *
 * They only tell where the memory of a reader is, and how much there is. All
 * other numbers above can be anything for the proofs. The functions look at them
 * again before they rely on them. That takes next to no time, and it would be
 * much harder to prove what start_picture() calculates for each file. */

/* Between two calls of the functions below, for the same picture */
#define READER(r, img) (object(r, sizeof(JpegReader)) && COMPONENTS(r) && READER_INPUT(r) && \
	((r)->started ? READER_STARTED(r, img) : READER_EMPTY(r) && RESULT_EMPTY(img)))
#define READER_STARTED(r, img) ((r)->components >= 1 && READER_ROWS(r) && READER_KEPT(r) && READER_LANES(r) && READER_RESULT(r, img))
#define COMPONENTS(r) ((r)->components >= 0 && (r)->components <= 4)
#define READER_INPUT(r) (object((r)->scan, sizeof(Scan)) && object((r)->codes, MOST_CODES * sizeof(Codes)) && object((r)->input, INPUT_ROOM))
#define READER_ROWS(r) ((r)->room >= 1 && object((r)->coefficients, (r)->room) && (r)->sample_room >= 1 && object((r)->samples, (r)->sample_room))
/* Only some files need these. */
#define READER_KEPT(r) ((r)->kept == NULL ? NOTHING_KEPT(r) : (r)->most_kept >= 1 && (r)->most_kept <= MOST_SCANS && \
	object((r)->kept, sizeof(Scan) * (r)->most_kept) && object((r)->kept_codes, MOST_CODES * sizeof(Codes) * (r)->most_kept) && \
	object((r)->kept_input, INPUT_ROOM * (r)->most_kept))
#define READER_LANES(r) (LANE_BLOCK(r, 0) && LANE_BLOCK(r, 1) && LANE_BLOCK(r, 2))
#define LANE_BLOCK(r, i) ((r)->lane_memory[i] == NULL || ((r)->lane_size[i] >= 1 && object((r)->lane_memory[i], (r)->lane_size[i])))

/* What becomes of the samples: planes, or pixels, which go to the frame directly
 * or through a filter. Functions that take both are proven for one kind after the
 * other, see "cases" in prove.mjs. Then the condition is a number. */
#ifdef FOR_PLANES
#define HAS_PLANES(img) FOR_PLANES
#else
#define HAS_PLANES(img) ((img)->planes != NULL)
#endif
#define READER_RESULT(r, img) (HAS_PLANES(img) ? \
	PLANES(img) && READER_PLANES(r, img) && NO_PIXELS(r) && (img)->frame == NULL && (img)->filter == NULL : \
	(img)->planes == NULL && FRAME(img) && READER_COLORS(r) && NO_PLANES(r) && READER_PIXELS(r, img))
#define READER_PLANES(r, img) (READER_PLANE(r, img, 0) && ((r)->components == 1 ? (r)->plane[1] == NULL && (r)->plane[2] == NULL : \
	READER_PLANE(r, img, 1) && READER_PLANE(r, img, 2)))
#define READER_PLANE(r, img, i) (PLANE((r)->plane[i]) && (r)->plane[i]->from == (r)->component[i].width && \
	(r)->plane[i]->y.from == (r)->component[i].height && PLANE_ROOM((r)->plane[i]) <= 1 << 27 && \
	PLANE_ROOM((r)->plane[i]) <= PLANES_BYTES(img) && within((img)->planes, (r)->plane[i]->out, (img)->planes + (PLANES_BYTES(img) - PLANE_ROOM((r)->plane[i]))))
#define PLANE_ROOM(p) PRODUCT(ROUND_UP(PLANE_H(p), PLANE_BLOCK(p)), (p)->stride)
#define READER_COLORS(r) ((r)->components == 1 ? (r)->wide == NULL && (r)->sums == NULL : \
	(r)->components >= 3 && (r)->wide_stride >= 1 && (r)->wide_stride <= 1 << 15 && \
	object((r)->wide, WIDE_BYTES(r)) && object((r)->sums, sizeof(int16_t) * (r)->wide_stride))
/* A row for each color. (A product of two variables makes proofs very slow.) */
#define WIDE_BYTES(r) ((r)->components > 3 ? 3 * (r)->wide_stride : 2 * (r)->wide_stride)
#define READER_PIXELS(r, img) ((img)->filter == NULL ? READER_FRAME(r, img) : READER_FILTER(r, img))
#define READER_FRAME(r, img) ((r)->pixels == NULL && (r)->out_w == (img)->width && (r)->out_h == (img)->height)
#define READER_FILTER(r, img) (FILTER_OF(img) && (img)->filter->w == (r)->out_w && (r)->pixel_stride == 4 * (r)->out_w && \
	object((r)->pixels, RING * (r)->pixel_stride))

/* Before the first scan there is nothing of that yet. */
#define READER_EMPTY(r) ((r)->coefficients == NULL && (r)->samples == NULL && NOTHING_KEPT(r) && NO_LANES(r) && NO_PIXELS(r) && NO_PLANES(r))
#define NOTHING_KEPT(r) ((r)->kept == NULL && (r)->kept_codes == NULL && (r)->kept_input == NULL)
#define NO_LANES(r) ((r)->lane_memory[0] == NULL && (r)->lane_memory[1] == NULL && (r)->lane_memory[2] == NULL)
#define NO_PIXELS(r) ((r)->wide == NULL && (r)->sums == NULL && (r)->pixels == NULL)
#define NO_PLANES(r) ((r)->plane[0] == NULL && (r)->plane[1] == NULL && (r)->plane[2] == NULL)
#define RESULT_EMPTY(img) ((img)->frame == NULL && (img)->planes == NULL && (img)->filter == NULL)

/* What changes before the first scan, while the header of the file is read, */
#define READER_BEGINS(r, img) FIELDS(r, w, base), whole((r)->codes), whole((r)->scan), FIELDS(r, coefficients, lane_size), PICTURE_BEGINS(img)
#define ROWS_START(r) FIELDS(r, coefficients, sample_room)
#define PIXELS_START(r) FIELDS(r, wide, pixel_stride)
#define PLANES_START(r) bytes((r)->plane, sizeof((r)->plane))
#define KEPT_START(r) FIELDS(r, kept, kept_input)
/* and afterwards: the numbers of the reader, */
#define PART_CHANGES(r) FIELDS(r, pos, base), whole((r)->codes), ALL_SEEN(r), whole((r)->scan), whole((r)->input)
#define SEGMENT_CHANGES(r) FIELDS(r, quant_known, late_profiles), whole((r)->codes)
#define ALL_SEEN(r) SEEN(r, 0), SEEN(r, 1), SEEN(r, 2), SEEN(r, 3)
#define SEEN(r, i) FIELDS(&(r)->component[i], quant, shift)
/* and its memory. A loop accepts only one place behind each condition. */
#define MEMORY_CHANGES(r) IF_ANY((r)->coefficients); IF_ANY((r)->kept); IF_ANY((r)->kept_codes); IF_ANY((r)->kept_input); LANE_MEMORY(r)
#define LANE_MEMORY(r) IF_ANY((r)->lane_memory[0]); IF_ANY((r)->lane_memory[1]); IF_ANY((r)->lane_memory[2])

/* What a row of the result changes, */
#define RESULT_CHANGES(r, img) FIELDS(r, row, first_row); IF_ANY((r)->samples); \
	HAS_PLANES(img) && IF_ANY((img)->planes); PLANE_PARTS(HAS_PLANES(img), (r)->plane[0]); \
	PLANE_PARTS(HAS_PLANES(img), (r)->plane[1]); PLANE_PARTS(HAS_PLANES(img), (r)->plane[2]); \
	!HAS_PLANES(img) && IF_ANY((r)->wide); !HAS_PLANES(img) && IF_ANY((r)->sums); !HAS_PLANES(img) && IF_ANY((r)->pixels); \
	!HAS_PLANES(img) && IF_ANY((img)->frame); FILTER_PARTS(!HAS_PLANES(img), (img)->filter)
#define PLANE_PARTS(when, p) when && (p) != NULL: FIELDS(p, done, window); \
	when && (p) != NULL && (p)->sums != NULL: whole((p)->sums); when && (p) != NULL && (p)->lines != NULL: whole((p)->lines)
/* and what is true again behind it */
#define RESULT_STATE(r, img) (HAS_PLANES(img) ? PLANES_STATE(r) : (img)->filter == NULL || FILTER_STATE((img)->filter))
#define PLANES_STATE(r) (PLANE_STATE((r)->plane[0]) && ((r)->components == 1 || (PLANE_STATE((r)->plane[1]) && PLANE_STATE((r)->plane[2]))))

/* Its memory at any time */
#define READER_OWNED(r) (OWNED((r)->coefficients) && OWNED((r)->samples) && OWNED((r)->kept) && OWNED((r)->kept_codes) && OWNED((r)->kept_input) && \
	OWNED((r)->lane_memory[0]) && OWNED((r)->lane_memory[1]) && OWNED((r)->lane_memory[2]) && OWNED((r)->wide) && OWNED((r)->sums) && OWNED((r)->pixels) && \
	ANY_PLANE((r)->plane[0]) && ANY_PLANE((r)->plane[1]) && ANY_PLANE((r)->plane[2]))
#define ANY_PLANE(p) ((p) == NULL || (object(p, sizeof(Plane)) && PLANE_OWNED(p)))
#define READER_MEMORY(r) (r)->coefficients, (r)->samples, (r)->kept, (r)->kept_codes, (r)->kept_input, \
	(r)->lane_memory[0], (r)->lane_memory[1], (r)->lane_memory[2], (r)->wide, (r)->sums, (r)->pixels; PLANE_MEMORY((r)->plane[0]); PLANE_MEMORY((r)->plane[1]); PLANE_MEMORY((r)->plane[2])
#define PLANE_MEMORY(p) (p) != NULL: (p), (p)->down.windows, (p)->down.weights, (p)->across.windows, (p)->across.weights, (p)->sums, (p)->lines

/* A reader for samples behind its start. Only colors need some more memory. */
#define SAMPLES_READY(r) (COMPONENTS(r) && (r)->components >= 1 && (r)->w >= 1 && (r)->w <= MOST_SAMPLES && (r)->h >= 1 && (r)->h <= MOST_SAMPLES && (r)->out_w == (r)->w && \
	READER_ROWS(r) && READER_KEPT(r) && NO_LANES(r) && NO_PLANES(r) && \
	((r)->components < 3 ? NO_PIXELS(r) : READER_COLORS(r) && object((r)->pixels, 4 * (r)->out_w)))
#define SAMPLES_BYTES(r) ((size_t) ((r)->components == 1 ? (r)->w : (r)->components == 2 ? 2 * (r)->w : (r)->components == 3 ? 3 * (r)->w : 4 * (r)->w))

/* What the functions below need, change and give */
#define NEW_READER(r) r == NULL || (object(r, sizeof(JpegReader)) && r->components == 0 && r->pos == 0 && !r->started && READER_INPUT(r) && READER_EMPTY(r))
#define ANY_READER(r) (object(r, sizeof(JpegReader)) && OWNED(r->scan) && OWNED(r->codes) && OWNED(r->input) && READER_OWNED(r))
#define READER_BLOCKS(r) r != NULL: r, r->scan, r->codes, r->input, r->coefficients, r->samples, r->kept, r->kept_codes, r->kept_input, \
	r->lane_memory[0], r->lane_memory[1], r->lane_memory[2], r->wide, r->sums, r->pixels; \
	r != NULL && PLANE_MEMORY(r->plane[0]); r != NULL && PLANE_MEMORY(r->plane[1]); r != NULL && PLANE_MEMORY(r->plane[2])
/* Whether the header has been read. jpeg_reader_push() has a proof for each of both. */
#ifndef IS_STARTED
#define IS_STARTED (r->started != 0)
#endif
#define PUSH_NEEDS(r, img) \
	needs(object(img, sizeof(Image)) && object(img->src, img->len) && READER(r, img)) \
	needs((r->started != 0) == IS_STARTED) needs(IS_STARTED || PROFILE(img->profile))
#define PUSH_CHANGES(r, img) PART_CHANGES(r), RESULT_CHANGES(r, img); MEMORY_CHANGES(r); !r->started: READER_BEGINS(r, img)
#define PUSH_GIVES(r, img) \
	gives(COMPONENTS(r) && (returned || r->started)) \
	gives(before(r->started) ? r->started && RESULT_STATE(r, img) : r->started ? READER_STARTED(r, img) : READER_EMPTY(r) && RESULT_EMPTY(img)) \
	gives(before(r->started) || PROFILE_THEN(img->profile))

#else
/* Other files only have a pointer, so nobody else can change a reader. But it relies on the picture.
 * Their proofs see a reader as something that knows this: between two calls, it has to stay the same.
 * jpeg-reader.c proves that this is enough, see check_told() and check_kept(). */
typedef struct JpegReader JpegReader;
#ifdef CBMC
struct JpegReader {
	const uint8_t *frame, *planes;
	const Filter *filter;
	int width, height, whole_colors, filter_w;
};
#endif
#define KNOWS_PICTURE(r, img) ((r)->frame == (img)->frame && (r)->planes == (img)->planes && (r)->filter == (img)->filter && \
	(r)->width == (img)->width && (r)->height == (img)->height && (r)->whole_colors == (img)->whole_colors && \
	((img)->filter == NULL || (r)->filter_w == (img)->filter->w))
/* Before the first scan, the picture has nothing. Proofs can look at both cases one after the other,
 * and then JPEG_FIRST is just 1 or 0. */
#ifdef JPEG_FIRST
#define JPEG_WAS_FIRST JPEG_FIRST
#else
#define JPEG_FIRST (img->frame == NULL && img->planes == NULL)
#define JPEG_WAS_FIRST (before(img->frame) == NULL && before(img->planes) == NULL)
#endif

#define NEW_READER(r) r == NULL ? missing(r) : JPEG_READER(r)
#define ANY_READER(r) JPEG_READER(r)
#define READER_BLOCKS(r) r
#define PUSH_NEEDS(r, img) \
	needs(object(img, sizeof(Image)) && object(img->src, img->len) && JPEG_READER(r)) \
	needs(!JPEG_FIRST || (missing(img->frame) && missing(img->planes) && missing(img->filter))) \
	JPEG_RESULT(needs, img, !JPEG_FIRST) \
	needs(JPEG_FIRST || KNOWS_PICTURE(r, img)) \
	needs(!JPEG_FIRST || PROFILE(img->profile))
#define PUSH_CHANGES(r, img) *r; JPEG_FIRST: PICTURE_BEGINS(img); \
	!JPEG_FIRST && IF_ANY(img->planes); !JPEG_FIRST && IF_ANY(img->frame); FILTER_PARTS(!JPEG_FIRST, img->filter)
#define PUSH_GIVES(r, img) \
	gives(!JPEG_WAS_FIRST || img->frame != NULL || img->planes != NULL || (missing(img->frame) && missing(img->planes) && missing(img->filter))) \
	JPEG_RESULT(gives, img, JPEG_WAS_FIRST && (img->frame != NULL || img->planes != NULL)) \
	gives(JPEG_WAS_FIRST || img->filter == NULL || FILTER_STATE(img->filter)) \
	gives(returned || img->frame != NULL || img->planes != NULL) \
	gives(KNOWS_PICTURE(r, img)) \
	gives(!JPEG_WAS_FIRST || PROFILE_THEN(img->profile))
#endif

#define JPEG_READER(r) object(r, sizeof(JpegReader))
/* All readers share some tables. Only jpeg-reader.c can see and change them. So
 * only its own proofs need to know that they change. */
#ifndef JPEG_TABLES
#define JPEG_TABLES
#endif

/* ---- Functions ---- */

JpegReader *jpeg_reader_new(void)
PROMISE(
	writes(JPEG_TABLES) writes(heap)
	gives(NEW_READER(returned))
);
void jpeg_reader_free(JpegReader *r)
PROMISE(
	needs(r == NULL || ANY_READER(r))
	writes(heap)
	frees(READER_BLOCKS(r))
);

/* Continue with what was added to img->src since the last time. It has to
 * start with the first marker. whole: there won't be more. Returns 0 once
 * the result is complete, JPEG_MORE if it isn't, 413 if it is too large, 415 for
 * files of a kind that nobody reads here, and 422 if something is wrong. For
 * JPEG_WHOLE, start again with another reader once the whole file is there.
 * Before the end of the file, a status only says that this can't go on.
 * Proof: cases FOR_PLANES IS_STARTED */
int jpeg_reader_push(JpegReader *r, Image *img, int whole)
PROMISE(
	PUSH_NEEDS(r, img)
	writes(JPEG_TABLES)
	writes(heap, PUSH_CHANGES(r, img))
	PUSH_GIVES(r, img)
);

/* How many rows are complete */
int jpeg_reader_rows(const JpegReader *r)
PROMISE(needs(JPEG_READER(r)) writes());

#ifdef KNOWS_JPEG_READER
/* ---- Samples for TIFF files ----
 *
 * These are for data that isn't a picture on its own. A new reader can do only one of both. */

/* Before jpeg_samples_start(): read what the data shares with others, quantization and codes. These
 * are a file without a picture. */
int jpeg_samples_tables(JpegReader *r, const uint8_t *file, size_t size)
PROMISE(
	needs(object(r, sizeof(JpegReader)) && r->components == 0 && r->pos == 0 && object(r->codes, MOST_CODES * sizeof(Codes)))
	needs(object(file, size))
	writes(r->plain, r->pos, r->behind_scan, SEGMENT_CHANGES(r), FIELDS(r, w, component))
	gives(returned || (r->components == 0 && r->pos == 0))
);
/* Get ready for JPEG data that is all there. ycc: whether three components are YCbCr, which become red, green
 * and blue. Then r->w, r->h and r->components tell what it has. The status is like that of
 * jpeg_reader_push(). */
int jpeg_samples_start(JpegReader *r, const uint8_t *file, size_t size, int ycc)
PROMISE(
	needs(object(r, sizeof(JpegReader)) && r->components == 0 && r->pos == 0 && !r->started && READER_INPUT(r) && READER_EMPTY(r))
	needs(object(file, size))
	writes(JPEG_TABLES)
	writes(whole(r), whole(r->scan), whole(r->codes), whole(r->input), heap)
	gives(points(r->scan, before(r->scan)) && points(r->codes, before(r->codes)) && points(r->input, before(r->input)))
	gives(returned ? READER_OWNED(r) : SAMPLES_READY(r))
);
/* The samples of all components for the pixels of the next row, reduced to 8 bits */
int jpeg_samples_row(JpegReader *r, const uint8_t *file, size_t size, uint8_t *out)
PROMISE(
	needs(object(r, sizeof(JpegReader)) && SAMPLES_READY(r) && object(file, size) && object(out, SAMPLES_BYTES(r)))
	writes(JPEG_TABLES)
	writes(FIELDS(r, base, filled), whole(r->coefficients), whole(r->samples), whole(out); IF_ANY(r->kept); IF_ANY(r->kept_input);
		IF_ANY(r->wide); IF_ANY(r->sums); IF_ANY(r->pixels))
);
#endif

/* The size at which to decode for a reduced picture: 1, 2, 4 or 8 samples
 * for a block of 8 */
int jpeg_scale(int w, int h, int out_w, int out_h)
PROMISE(
	needs(w >= 1 && w <= MOST_SAMPLES && h >= 1 && h <= MOST_SAMPLES && out_w >= 1 && out_w <= MOST_SAMPLES && out_h >= 1 && out_h <= MOST_SAMPLES)
	writes()
	gives(returned == 1 || returned == 2 || returned == 4 || returned == 8)
);
