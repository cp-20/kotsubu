/* The lossy encoder of a folder (ENCODER), as it is */
#include <emscripten.h>
#include <math.h>
static int stats[64];
#include ENCODER
static float K[80];
static Output out;
EMSCRIPTEN_KEEPALIVE float *knobs(void) { return K; }
EMSCRIPTEN_KEEPALIVE int *numbers(void) { return stats; }
EMSCRIPTEN_KEEPALIVE int encode(const uint8_t *bgra, int w, int h, int quality, uint8_t *to)
{
	Vp8Tuning t;
#ifdef SIDE
	vp8_tuning(&t, quality, w < h ? w : h);
#else
	vp8_tuning(&t, quality);
#endif
#ifdef KNOBS
	/* 15: more places for the waves; 9, 11, 12: places for the means of colors, of brightness, and for the averages */
	if (ready && K[0] != K[0]) {
		if (K[15] == K[15]) t.step += K[15];
		if (K[9] == K[9]) t.chroma_mean = K[9];
		if (K[11] == K[11]) t.mean = K[11];
		if (K[12] == K[12]) t.second = K[12];
	}
#endif
	Vp8 *v = vp8_new(&t);
	if (!v || !vp8_add(v, bgra, 4 * w, w, h, NULL, 0) || !vp8_flush(v)) return 0;
	const size_t size = vp8_size(v, 0), all = 20 + size + (size & 1);
	output_clear(&out);
	vp8_write(v, 0, &out);
	uint32_t *head = (uint32_t *) to;
	memcpy(to, "RIFF", 4); head[1] = all - 8; memcpy(to + 8, "WEBPVP8 ", 8); head[4] = size;
	uint8_t *p = to + 20;
	for (const Piece *q = out.first; q; q = q->next) { memcpy(p, q->data, q->size); p += q->size; }
	*p = 0;
	vp8_free(v);
	return all;
}
