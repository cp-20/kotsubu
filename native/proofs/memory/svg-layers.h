/* One independent channel and one pixel of a layer. Blue occupies
 * the low byte. A zero alpha skips a layer even when its colors
 * were not premultiplied. */
#pragma once

anything(layer_place);
anything(layer_channel);
#define LAYER_K ((unsigned) layer_channel & 3)
#define LAYER_C(v, i) ((v) >> (8 * (i)) & 255)
#define LAYER_AT(v) LAYER_C(v, LAYER_K)
#define LAYER_A(v) ((v) >> 24)
#define LAYER_FADE(v, a) (((v) * (a) + 127u) / 255u)
#define LAYER_SUM(a, b) ((a) + (b) > 255 ? 255 : (a) + (b))
#define LAYER_PLUS(u, v, i) LAYER_SUM(LAYER_C(u, i), LAYER_C(v, i))
#define LAYER_ALPHA(a, b) (255u - LAYER_FADE(255u - (a), 255u - (b)))
#define LAYER_READ(v, k) ((v)[layer_place] >> (8 * (k)) & 255)
#define LAYER_EDGE(shape) LAYER_A((shape)[layer_place])
#define LAYER_OVER(u, v, a, b, m, out) (!(a) ? (out) == (v) : !(b) ? (out) == (u) : \
	(m) == BLEND_PLUS ? LAYER_AT(out) == LAYER_PLUS(u, v, LAYER_K) : \
	LAYER_A(out) == LAYER_ALPHA(a, b) && LAYER_AT(out) <= LAYER_A(out))
#define LAYER_ON_TOP(old, mode) (LAYER_FADE(LAYER_READ(from, 3), alpha) == 0 ? \
	(LAYER_A(old) ? LAYER_AT(to[layer_place]) == LAYER_AT(old) : LAYER_AT(to[layer_place]) == LAYER_FADE(LAYER_READ(from, LAYER_K), alpha)) : \
	!LAYER_A(old) ? LAYER_AT(to[layer_place]) == LAYER_FADE(LAYER_READ(from, LAYER_K), alpha) : \
	(mode) == BLEND_PLUS ? LAYER_AT(to[layer_place]) == LAYER_SUM(LAYER_AT(old), LAYER_FADE(LAYER_READ(from, LAYER_K), alpha)) : \
	LAYER_A(to[layer_place]) == LAYER_ALPHA(LAYER_A(old), LAYER_FADE(LAYER_READ(from, 3), alpha)) && LAYER_AT(to[layer_place]) <= LAYER_A(to[layer_place]))
#define LAYER_PART(old) (LAYER_AT(to[layer_place]) == LAYER_FADE(LAYER_AT(old), 255u - LAYER_EDGE(shape)) + \
	LAYER_FADE(LAYER_READ(from, LAYER_K), LAYER_EDGE(shape)))
