/* The filters that bring back details, section 7.17 of the specification. This
 * file is included for samples of 1 and of 2 bytes, with Sample as their type
 * and NAME() for the names. */

/* Samples from x - 3 on, as many as `count` and 3 more on both sides. Beyond the picture, the last ones are repeated. */
INLINE void
NAME(take_area)(uint16_t *out, const Sample *row, int x, int count, int w)
{
	const int from = larger(x - 3, 0), end = smaller(x + count + 3, w);
	for (int i = from; i < end; i += 8)
		wasm_v128_store(out + i - x + 3, NAME(eight)(row + i));
	for (int i = x - 3; i < from; i++)
		out[i - x + 3] = row[0];
	for (int i = end; i < x + count + 3; i++)
		out[i - x + 3] = row[w - 1];
}

/* Rows `from` to `to` of a plane, which are in one stripe of 64 rows of luma.
 * The filters see two rows above and below it, which are different ones. */
static void
NAME(restore_stripe)(const Decoder *d, int plane, uint8_t *to, const uint8_t *in, const uint8_t *const *around, int stride, int h)
{
	const Frame *const f = d->frame;
	const int half_w = plane ? d->sequence->half_w : 0, w = (f->w + half_w) >> half_w, shift = f->unit_shift[plane];
	/* A part of chroma can have only 32 columns. */
	const int bits = d->sequence->bits, step = smaller(1 << shift, 64);
	for (int x = 0; x < w; x += step) {
		const Restoration *const r = d->restoration[plane] + smaller(x >> shift, d->parts_in_row[plane] - 1);
		Sample *const out = (Sample *) to + x;
		const int count = smaller(w - x, step);
		if (r->type == NOT_RESTORED) {
			for (int y = 0; y < h; y++)
				memcpy((uint8_t *) out + y * stride, (const Sample *) (in + y * stride) + x, count * sizeof(Sample));
			continue;
		}
		Area area;
		uint16_t result[64][AREA_ROW];
		for (int y = -3; y < h + 3; y++)
			NAME(take_area)(area[y + 3], (const Sample *) (y < 0 ? around[larger(y, -2) + 2] : y >= h ? around[smaller(y - h, 1) + 2] : in + y * stride), x, count, w);
		if (r->type == WIENER)
			restore_wiener(result, area, count, h, r, bits);
		else
			restore_guided(result, area, count, h, r, bits, d->boxes);
		/* This writes behind the pixels, where the next ones or none follow. */
		for (int y = 0; y < h; y++)
			for (int i = 0; i < count; i += 8)
				NAME(put_eight)((Sample *) ((uint8_t *) out + y * stride) + i, wasm_v128_load(result[y] + i));
	}
}
