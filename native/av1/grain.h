/* Adds film grain to the rows that are ready. This file is included for samples
 * of 1 and of 2 bytes, with Sample as their type and NAME() for the names. */

/* How strong the noise is, with a line between the numbers for 8 bits */
static int
NAME(noise_strength)(const uint8_t *strength, int level, int more)
{
	const int i = level >> more, part = level & ((1 << more) - 1);
	return more ? strength[i] + (((strength[i + 1] - strength[i]) * part + (1 << (more - 1))) >> more) : strength[i];
}

static void
NAME(add_grain)(Decoder *d, int plane)
{
	const Sequence *const q = d->sequence;
	const Grain *const g = &d->frame->grain;
	const int half_w = plane ? q->half_w : 0, half_h = plane ? q->half_h : 0, width = d->frame->w, w = (width + half_w) >> half_w;
	const int from = d->shown.first >> half_h, to = (d->shown.end + half_h) >> half_h, more = q->bits - 8;
	const int least = g->narrow_range ? 16 << more : 0, most = g->narrow_range ? (plane && q->matrix ? 240 : 235) << more : (256 << more) - 1;
	const int mult = plane ? g->mult[plane - 1] - 128 : 0, luma_mult = plane ? g->luma_mult[plane - 1] - 128 : 0;
	const int offset = plane ? (g->offset[plane - 1] - 256) * (1 << more) : 0;
	for (int y = from; y < to; y++) {
		const Sample *const in = (const Sample *) (d->shown.rows[plane] + (y - from) * d->shown.stride[plane]);
		const Sample *const luma = (const Sample *) (d->shown.rows[0] + ((y << half_h) - d->shown.first) * d->shown.stride[0]);
		Sample *const out = (Sample *) (d->noisy[plane] + (y - from) * d->shown.stride[plane]);
		noise_row(d->noise, g, q, plane, y, width, d->noise_row);
		for (int x = 0; x < w; x++) {
			int level = in[x];
			if (plane) {
				level = half_w ? (luma[2 * x] + luma[smaller(2 * x + 1, width - 1)] + 1) >> 1 : luma[x];
				if (!g->from_luma)
					level = limit(((level * luma_mult + in[x] * mult) >> 6) + offset, 0, (256 << more) - 1);
			}
			const int strength = NAME(noise_strength)(d->noise->strength[plane], level, more);
			out[x] = limit(in[x] + ((strength * d->noise_row[x] + (1 << g->scaling_shift >> 1)) >> g->scaling_shift), least, most);
		}
	}
}
