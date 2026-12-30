/* Makes rows wider if a picture was coded with fewer columns, section 7.16 of
 * the specification. This file is included for samples of 1 and of 2 bytes,
 * with Sample as their type and NAME() for the names. */

static void
NAME(widen_rows)(const Decoder *d, int plane, uint8_t *to, const uint8_t *from, int rows)
{
	const Frame *const f = d->frame;
	const int half_w = plane ? d->sequence->half_w : 0, w = (f->coded_w + half_w) >> half_w, all = (f->w + half_w) >> half_w;
	/* Places in units of 1 / 16384 */
	const int step = ((w << 14) + all / 2) / all, wrong = all * step - (w << 14);
	const int first = ((-((all - w) << 13) + all / 2) / all + 128 - wrong / 2) & 16383, last = d->columns[plane > 0] * 4 - 1;
	for (int y = 0; y < rows; y++) {
		const Sample *const in = (const Sample *) (from + y * d->stride[plane]);
		Sample *const out = (Sample *) (to + y * d->wide_stride[plane]);
		for (int x = 0; x < all; x++) {
			const int at = first + x * step;
			const int8_t *const taps = upscale_taps[(at & 16383) >> 8];
			int sum = 64;
			for (int i = 0; i < 8; i++)
				sum -= taps[i] * in[limit((at >> 14) - 4 + i, 0, last)];
			out[x] = limit(sum >> 7, 0, (1 << d->sequence->bits) - 1);
		}
	}
}
