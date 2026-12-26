/* The lossy encoder with knobs, for experiments */
#include <emscripten.h>
#include <math.h>
float K[80];
int stats[64];
#define KNOB(i, usual) (isnan(K[i]) ? (usual) : K[i])
#define PROTO 1
static int segment_count[4], segment_step[4], segments_on, segment_at;
#include "../vp8/encoder.c"

static Output out;
EMSCRIPTEN_KEEPALIVE float *knobs(void) { return K; }
EMSCRIPTEN_KEEPALIVE int *numbers(void) { return stats; }
static int encode_once(const uint8_t *bgra, int w, int h, int quality, uint8_t *to);
EMSCRIPTEN_KEEPALIVE int encode(const uint8_t *bgra, int w, int h, int quality, uint8_t *to)
{
	static TokenProbs seen;
	learn_costs(vp8_token_probs);
	int n = encode_once(bgra, w, h, quality, to);
	for (int k = 0; k < KNOB(45, 0); k++) { memcpy(seen, probs, sizeof(seen)); learn_costs(seen); n = encode_once(bgra, w, h, quality, to); }
	return n;
}
static int encode_once(const uint8_t *bgra, int w, int h, int quality, uint8_t *to)
{
	Vp8Tuning t;
	vp8_tuning(&t, quality);
	t.dead_dc = KNOB(0, t.dead_dc);
	t.dead_ac = KNOB(1, t.dead_ac);
	t.dead_chroma = KNOB(2, t.dead_chroma);
	t.submode_weight = KNOB(3, t.submode_weight);
	t.mode_weight = KNOB(4, t.mode_weight);
	t.chroma_weight = KNOB(5, t.chroma_weight);
	t.split_penalty = KNOB(6, t.split_penalty);
	t.chroma_dc = KNOB(9, t.chroma_dc);
	t.step += KNOB(15, 0);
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
