/* The headers of an AV1 stream: what all of its frames have in common, and what
 * is special about one of them. The comments name the sections of the
 * specification, https://aomediacodec.github.io/av1-spec/ */
#pragma once
#include <stdint.h>
#include "../contracts.h"

/* Numbers of a few bits each */
typedef struct {
	const uint8_t *data;
	uint32_t size;
	/* The next bit */
	uint32_t at;
	/* It ended too early. All further numbers are 0. */
	int ended;
} Bits;

/* A stream is made of units ("OBUs"). */
enum { SEQUENCE = 1, DELIMITER, FRAME_HEADER, TILES, METADATA, FRAME, HEADER_AGAIN, TILE_LIST, PADDING = 15 };

typedef struct {
	int type;
	int time_layer, space_layer, has_layer;
	/* What is in it */
	const uint8_t *data;
	uint32_t size;
} Unit;

/* The next unit at `at`. Returns the place after it, or 0 if it's damaged. */
uint32_t next_unit(const uint8_t *data, uint32_t size, uint32_t at, Unit *u)
PROMISE(
	needs(object(data, size) && object(u, sizeof(Unit)) && at < size && size <= INT32_MAX)
	writes(*u)
	gives(returned == 0 || returned > at && returned <= size)
	gives(!returned || u->size <= size && within(data, u->data, data + (size - u->size)))
);

/* Units end with a bit that is 1, and then only zeros. Is that the one? */
int is_end(const uint8_t *data, uint32_t size, uint32_t at)
PROMISE(
	needs(object(data, size) && size <= INT32_MAX / 8)
	writes()
);

enum { LAYERS = 32 };

/* Section 5.5 */
typedef struct {
	uint8_t profile, still, short_header;
	/* Bits per sample: 8, 10 or 12 */
	uint8_t bits;
	/* 1 or 3 */
	uint8_t planes;
	/* Is there only one sample of chroma for two of luma in this direction? */
	uint8_t half_w, half_h;
	uint8_t primaries, transfer, matrix, full_range, position;
	uint8_t separate_v;
	uint8_t big_squares, filter_intra, edge_filter, superres, cdef, restoration, grain;
	/* Tools between frames */
	uint8_t interintra, masks, warps, two_filters, distances, motion_field;
	/* How many bits the order of frames has, or 0 */
	uint8_t order_bits;
	/* 2: each frame decides */
	uint8_t screen_tools, whole_vectors;
	uint8_t w_bits, h_bits;
	uint8_t delta_id_bits, id_bits;
	/* How often frames are shown is only skipped. */
	uint8_t model, equal_times, delay_bits, removal_bits, time_bits;
	uint8_t points;
	uint8_t point_model[LAYERS];
	uint16_t point_layers[LAYERS];
	/* The largest size of a frame */
	int w, h;
} Sequence;

int read_sequence(Sequence *s, const uint8_t *data, uint32_t size)
PROMISE(
	needs(object(s, sizeof(Sequence)) && object(data, size) && size <= INT32_MAX / 8)
	writes(*s)
	gives(returned == 0 || returned == 415 || returned == 422)
	gives(returned || s->w >= 1 && s->w <= 65536 && s->h >= 1 && s->h <= 65536)
	gives(returned || (s->planes == 1 || s->planes == 3) && (s->bits == 8 || s->bits == 10 || s->bits == 12))
	gives(returned || s->half_w <= 1 && s->half_h <= s->half_w)
);

enum { KEY_FRAME, INTER_FRAME, INTRA_FRAME, SWITCH_FRAME };
enum { SEGMENTS = 8, FEATURES = 8, SLOTS = 8, REFERENCES = 7, MOST_TILES = 64 };
/* What a segment can change */
enum { SEGMENT_STEP, SEGMENT_LEVEL, SEGMENT_REFERENCE = 5, SEGMENT_SKIP, SEGMENT_GLOBAL };
enum { NOT_RESTORED, WIENER, GUIDED, SWITCHABLE };
enum { NOT_MOVED, MOVED, TURNED, SHEARED };

/* Section 5.9.30 */
typedef struct {
	uint8_t on, from_luma, overlap, narrow_range;
	uint8_t counts[3];
	/* A line through points: the noise for each level of a plane */
	uint8_t points[3][14][2];
	uint8_t scaling_shift, lag, coefficient_shift, scale_shift;
	int8_t luma[24], chroma[2][25];
	int16_t mult[2], luma_mult[2], offset[2];
	uint16_t seed;
} Grain;

/* What the next frames can take over from this one */
typedef struct {
	int32_t motion[8][6];
	int8_t reference_deltas[8], mode_deltas[2];
	/* One bit for each feature, and its value */
	uint8_t features[SEGMENTS];
	int16_t values[SEGMENTS][FEATURES];
} Carried;

/* A frame that later ones can refer to */
typedef struct {
	uint8_t valid, type, showable;
	uint8_t bits, half_w, half_h, planes;
	uint8_t order, orders[8];
	uint32_t id;
	int w, h, coded_w, render_w, render_h, columns, rows;
	Carried carried;
	Grain grain;
} Slot;

/* Section 5.9 */
typedef struct {
	/* Only show the frame in this slot, or -1 */
	int existing;
	uint8_t type, intra, shown, showable, resilient;
	uint8_t fixed_odds, keep_odds, screen_tools, whole_vectors;
	uint32_t id;
	uint8_t order, orders[8], from_later[8];
	/* The slot whose odds and so on are the start, or -1 */
	int primary;
	uint8_t refresh;
	/* The size that is coded, and w before superres makes it smaller */
	int coded_w, w, h, render_w, render_h;
	/* Eighths of a pixel per pixel of the result */
	uint8_t denominator;
	/* Squares of 4x4 pixels, always even numbers */
	int columns, rows;
	uint8_t copies;
	uint8_t slots[REFERENCES];
	uint8_t fine_vectors, filter, switchable_motion, motion_field;

	/* Tiles, by squares of 4x4 */
	int tile_columns, tile_rows, tile_bits, context_tile, tile_size_bytes;
	int column_starts[MOST_TILES + 1], row_starts[MOST_TILES + 1];

	/* The steps between coefficients */
	uint8_t step;
	int8_t dc_delta[3], ac_delta[3];
	uint8_t weights, weight_level[3];

	uint8_t segments, segment_map, segment_prediction;
	/* The segment is known before a block tells if it has coefficients. */
	uint8_t segment_first;
	uint8_t last_segment;
	uint8_t delta_step, delta_step_shift, delta_level, delta_level_shift, delta_levels;
	uint8_t lossless[SEGMENTS], all_lossless;

	/* Filters: for vertical and horizontal edges of luma, U, and V */
	uint8_t levels[4], sharpness, level_deltas;
	uint8_t cdef, damping, cdef_bits, luma_strength[8], chroma_strength[8];
	uint8_t restoration[3], unit_shift[3];

	uint8_t choose_size, choose_references;
	int skip_references[2];
	uint8_t skip_modes, warps, few_kinds;
	uint8_t motion_type[8];
	Carried carried;
	Grain grain;
} Frame;

/* What the header of a frame depends on */
typedef struct {
	Sequence sequence;
	Slot slots[SLOTS];
	uint32_t id;
	/* The layer of the unit that has the header */
	int time_layer, space_layer;
} Stream;

/* How much later a frame is shown than another one. Only the lowest bits of their
 * numbers are known. */
int time_between(const Sequence *s, int a, int b)
PROMISE(
	needs(object(s, sizeof(Sequence)) && s->order_bits <= 8 && a >= 0 && a <= 255 && b >= 0 && b <= 255)
	writes()
	gives(returned >= -128 && returned < 128)
);

/* Section 7.20: later frames can refer to this one. */
void keep_frame(Stream *s, const Frame *f)
PROMISE(
	needs(object(s, sizeof(Stream)) && object(f, sizeof(Frame)))
	writes(*s)
);

/* The header of a frame, which ends at bit `*end`. Slots that become invalid
 * change, but nothing else in the stream. Returns 0, or 415 or 422. */
int read_frame_header(Frame *f, Stream *s, const uint8_t *data, uint32_t size, uint32_t *end)
PROMISE(
	needs(object(f, sizeof(Frame)) && object(s, sizeof(Stream)) && object(data, size) && object(end, 4) && size <= INT32_MAX / 8)
	needs(s->sequence.w >= 1 && s->sequence.w <= 65536 && s->sequence.h >= 1 && s->sequence.h <= 65536)
	writes(*f, *s, *end)
	gives(returned == 0 || returned == 415 || returned == 422)
	gives(returned || *end <= size * 8)
);
