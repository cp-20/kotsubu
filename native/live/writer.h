/* Only used for VP8 residuals. Keep the arithmetic coder in Wasm locals
 * across the decisions for a block. The buffer and pending 0xff run remain
 * in libwebp's writer, so its growth and carry handling do not change. */
typedef struct {
	unsigned range, value;
	int pending;
} LiveWord;

extern void live_emit_byte(VP8BitWriter *bw, unsigned bits);

static inline LiveWord
live_word(const VP8BitWriter *bw)
{
	return (LiveWord) { bw->range, bw->value, bw->nb_bits };
}

static inline __attribute__((always_inline)) int
live_bit(LiveWord *w, VP8BitWriter *bw, int bit, int prob)
{
	const unsigned split = ((w->range * prob) >> 8) + 1;
	const unsigned width = bit ? w->range + 1 - split : split;
	const int shift = __builtin_clz(width) - 24;
	w->value = (w->value + (bit ? split : 0)) << shift;
	w->range = (width << shift) - 1;
	w->pending += shift;
	/* An update adds at most seven bits. Emit at the very same point
	 * as VP8PutBit, including any carry in the ninth bit. */
	if (w->pending > 0) {
		const int s = 8 + w->pending;
		const unsigned byte = w->value >> s;
		w->value -= byte << s;
		w->pending -= 8;
		live_emit_byte(bw, byte);
	}
	return bit;
}

static inline int
live_finish_word(VP8BitWriter *bw, const LiveWord *w, int result)
{
	bw->range = w->range;
	bw->value = w->value;
	bw->nb_bits = w->pending;
	return result;
}
