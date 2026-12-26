/* The first partition and the spans behind it, as in Spec/Vp8HeaderPlaces.lean.
 * Keep the input file and the dimensions apart from what the reader stores. */
#pragma once

static struct {
	const uint8_t *data;
	uint32_t size;
	int width, height, kept;
} said_file;

#define VP8_FILE(p, n, w, h) (points(said_file.data, p) && said_file.size == (n) && said_file.width == (w) && said_file.height == (h))
#define VP8_HEADER_SIZE(p) ((p)[0] / 32 + 8 * (p)[1] + 2048 * (p)[2])
#define VP8_DIMENSION(p, i) ((p)[i] + 256 * ((p)[(i) + 1] % 64))
/* The three flag bits are key frame (0), high bit of version (0), visible (1). */
#define VP8_FIRST_PART(p, n, w, h) ((n) < 10 || ((p)[0] & 25) != 16 || (p)[3] != 157 || (p)[4] != 1 || (p)[5] != 42 || \
	VP8_DIMENSION(p, 6) != (w) || VP8_DIMENSION(p, 8) != (h) || VP8_HEADER_SIZE(p) > (n) - 10 ? -1 : VP8_HEADER_SIZE(p))

/* The four limits of smoothing for every lane. */
#define VP8_CLAMP(v, most) ((v) <= 0 ? 0 : (v) < (most) ? (v) : (most))
#define VP8_RAW(level, sharp) ((level) / ((sharp) > 4 ? 4 : (sharp) ? 2 : 1))
#define VP8_BOUND(level, sharp) ((sharp) && VP8_RAW(level, sharp) > 9 - (sharp) ? 9 - (sharp) : VP8_RAW(level, sharp))
#define VP8_LIMIT(level, sharp) (VP8_BOUND(level, sharp) ? VP8_BOUND(level, sharp) : 1)
#define VP8_ROUGH(level, simple) ((simple) ? 0 : (level) >= 40 ? 3 : (level) >= 15 ? 2 : 1)
#define VP8_LANE(s, l, sharp, simple, k) (wasm_u8x16_extract_lane((s).outer, k) == 2 * (l) + VP8_LIMIT(l, sharp) + 4 && \
	wasm_u8x16_extract_lane((s).inner, k) == 2 * (l) + VP8_LIMIT(l, sharp) && \
	wasm_u8x16_extract_lane((s).interior, k) == ((simple) ? 255 : VP8_LIMIT(l, sharp)) && \
	wasm_u8x16_extract_lane((s).rough, k) == VP8_ROUGH(l, simple))
