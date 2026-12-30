/* The filter at the edges of transforms, section 7.14 of the specification. It
 * depends on pixels which are at most half a transform away, so edges in the
 * same direction don't share any. That's why the order of them doesn't matter,
 * and one vector can have pixels from 16 places of an edge, or from 8 if their
 * samples have 2 bytes.
 *
 * This file is included for both kinds of samples, with Sample as their type
 * and NAME() for the names. */

enum { NAME(UNITS) = NAME(LANES) / 4 };

/* Changes pixels along an edge: rows of them are `stride` samples apart, and p
 * is the first one behind it. `sizes` is 0 where there is no edge, and otherwise
 * 1, 2 or 3 for transforms with 4, 8 or more pixels. `reach` is how many pixels
 * on each side can matter. Returns how many of them have changed. */
INLINE int
NAME(filter_edge)(Sample *p, int stride, vec sizes, const Limits *l, int reach, int bits)
{
	vec x[14], y[14];
#pragma clang loop unroll(full)
	for (int i = 7 - reach; i < 7 + reach; i++)
		x[i] = wasm_v128_load(p + (i - 7) * stride);
	const vec near = NAME(most)(NAME(apart)(x[5], x[6]), NAME(apart)(x[8], x[7]));
	vec stop = wasm_v128_or(NAME(above)(near, l->inner),
		NAME(above)(NAME(difference)(NAME(apart)(x[6], x[7]), NAME(apart)(x[5], x[8])), l->all));
	vec flat = SPLAT8(0);
	if (reach > 2) {
		vec far = NAME(most)(NAME(apart)(x[4], x[5]), NAME(apart)(x[9], x[8]));
		vec slope = NAME(most)(near, NAME(most)(NAME(apart)(x[4], x[6]), NAME(apart)(x[9], x[7])));
		if (reach > 3) {
			far = NAME(most)(far, NAME(most)(NAME(apart)(x[3], x[4]), NAME(apart)(x[10], x[9])));
			slope = NAME(most)(slope, NAME(most)(NAME(apart)(x[3], x[6]), NAME(apart)(x[10], x[7])));
		}
		const vec large = NAME(is_above)(sizes, NAME(same)(1, 0));
		stop = wasm_v128_or(stop, wasm_v128_and(NAME(above)(far, l->inner), large));
		flat = wasm_v128_and(NAME(is_none)(NAME(above)(slope, NAME(same)(1, bits))), large);
	}
	const vec chosen = wasm_v128_and(NAME(is_none)(stop), NAME(is_above)(sizes, SPLAT8(0)));
	if (!wasm_v128_any_true(chosen))
		return 0;
	flat = wasm_v128_and(flat, chosen);
	const vec steep = wasm_v128_andnot(chosen, flat);
#pragma clang loop unroll(full)
	for (int i = 5; i < 9; i++)
		y[i] = x[i];
	NAME(soften)(y, NAME(is_none)(NAME(above)(near, l->high)), steep, bits);
	int changed = 2;
	if (reach > 2 && wasm_v128_any_true(flat)) {
		vec z[14];
		const int n = reach > 3 ? 3 : 2;
		changed = n;
#pragma clang loop unroll(full)
		for (int i = 7 - n; i < 7 + n; i++)
			if (i < 5 || i > 8)
				y[i] = x[i];
		if (reach > 4) {
			vec slope = NAME(most)(NAME(apart)(x[0], x[6]), NAME(apart)(x[13], x[7]));
#pragma clang loop unroll(full)
			for (int i = 1; i < 3; i++) {
				slope = NAME(most)(slope, NAME(apart)(x[i], x[6]));
				slope = NAME(most)(slope, NAME(apart)(x[13 - i], x[7]));
			}
			const vec wide = wasm_v128_and(wasm_v128_and(flat, NAME(is_above)(sizes, NAME(same)(2, 0))),
				NAME(is_none)(NAME(above)(slope, NAME(same)(1, bits))));
			if (wasm_v128_any_true(wide)) {
				changed = 6;
				NAME(blur)(x, z, 6);
#pragma clang loop unroll(full)
				for (int i = 1; i < 13; i++)
					y[i] = wasm_v128_bitselect(z[i], i < 4 || i > 9 ? x[i] : y[i], wide);
				flat = wasm_v128_andnot(flat, wide);
			}
		}
		NAME(blur)(x, z, n);
#pragma clang loop unroll(full)
		for (int i = 7 - n; i < 7 + n; i++)
			y[i] = wasm_v128_bitselect(z[i], y[i], flat);
	}
	for (int i = 7 - changed; i < 7 + changed; i++)
		wasm_v128_store(p + (i - 7) * stride, y[i]);
	return changed;
}

/* The same for each distance that pixels can have to an edge that they change */
STEP int
NAME(filter_small)(Sample *p, int stride, vec sizes, const Limits *l, int bits)
{
	return NAME(filter_edge)(p, stride, sizes, l, 2, bits);
}

STEP int
NAME(filter_chroma)(Sample *p, int stride, vec sizes, const Limits *l, int bits)
{
	return NAME(filter_edge)(p, stride, sizes, l, 3, bits);
}

STEP int
NAME(filter_middle)(Sample *p, int stride, vec sizes, const Limits *l, int bits)
{
	return NAME(filter_edge)(p, stride, sizes, l, 4, bits);
}

STEP int
NAME(filter_large)(Sample *p, int stride, vec sizes, const Limits *l, int bits)
{
	return NAME(filter_edge)(p, stride, sizes, l, 7, bits);
}

INLINE int
NAME(filter_sizes)(Sample *p, int stride, uint32_t sizes, const Limits *l, int chroma, int bits)
{
	const vec lanes = NAME(each_unit)(sizes, 0);
	if (!(sizes & 0x02020202))
		return NAME(filter_small)(p, stride, lanes, l, bits);
	if (chroma)
		return NAME(filter_chroma)(p, stride, lanes, l, bits);
	return (sizes & sizes >> 1 & 0x01010101 ? NAME(filter_large) : NAME(filter_middle))(p, stride, lanes, l, bits);
}

/* One layer of a transposition: the highest bit of the number of a vector becomes
 * the lowest one of the places in it, and the other way around. */
INLINE void
NAME(turn_some)(vec *v, int count)
{
	vec out[16];
#pragma clang loop unroll(full)
	for (int i = 0; i < count / 2; i++) {
		out[2 * i] = NAME(zip_low)(v[i], v[i + count / 2]);
		out[2 * i + 1] = NAME(zip_high)(v[i], v[i + count / 2]);
	}
#pragma clang loop unroll(full)
	for (int i = 0; i < count; i++)
		v[i] = out[i];
}

/* A vertical edge: its pixels become rows for the filter. */
STEP void
NAME(filter_turned)(Sample *p, int stride, uint32_t sizes, const Limits *l, int chroma, int bits)
{
	enum { LANES = NAME(LANES) };
	/* There are 8 pixels on each side. */
	vec rows[16], v[16];
	const int large = !chroma && sizes & sizes >> 1 & 0x01010101, middle = sizes & 0x02020202;
	if (large) {
		for (int half = 0; half < 16; half += LANES) {
			for (int i = 0; i < LANES; i++)
				v[i] = wasm_v128_load(p + i * stride - 8 + half);
			for (int i = LANES; i > 1; i /= 2)
				NAME(turn_some)(v, LANES);
			for (int i = 0; i < LANES; i++)
				rows[half + i] = v[i];
		}
	} else if (middle) {
		if (LANES == 16)
#pragma clang loop unroll(full)
			for (int i = 0; i < 8; i++)
				v[i] = NAME(zip_low)(wasm_v128_load64_zero(p + i * stride - 4), wasm_v128_load64_zero(p + (i + 8) * stride - 4));
		else
#pragma clang loop unroll(full)
			for (int i = 0; i < 8; i++)
				v[i] = wasm_v128_load(p + i * stride - 4);
		for (int i = 8; i > 1; i /= 2)
			NAME(turn_some)(v, 8);
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			rows[4 + i] = v[i];
	} else {
		if (LANES == 16) {
#pragma clang loop unroll(full)
			for (int i = 0; i < 8; i++)
				v[i] = NAME(zip_low)(wasm_v128_load32_zero(p + i * stride - 2), wasm_v128_load32_zero(p + (i + 8) * stride - 2));
#pragma clang loop unroll(full)
			for (int i = 0; i < 4; i++)
				v[i] = NAME(zip_low)(v[i], v[i + 4]);
		} else {
#pragma clang loop unroll(full)
			for (int i = 0; i < 4; i++)
				v[i] = NAME(zip_low)(wasm_v128_load64_zero(p + i * stride - 2), wasm_v128_load64_zero(p + (i + 4) * stride - 2));
		}
		for (int i = 4; i > 1; i /= 2)
			NAME(turn_some)(v, 4);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			rows[6 + i] = v[i];
	}
	const int changed = NAME(filter_sizes)((Sample *) (rows + 8), LANES, sizes, l, chroma, bits);
	if (changed > 3) {
		for (int half = 0; half < 16; half += LANES) {
			for (int i = 0; i < LANES; i++)
				v[i] = rows[half + i];
			for (int i = LANES; i > 1; i /= 2)
				NAME(turn_some)(v, LANES);
			for (int i = 0; i < LANES; i++)
				wasm_v128_store(p + i * stride - 8 + half, v[i]);
		}
	} else if (changed > 2) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			v[i] = rows[4 + i];
		for (int i = 8; i > 1; i /= 2)
			NAME(turn_some)(v, 8);
#pragma clang loop unroll(full)
		for (int i = 0; i < 8; i++)
			if (LANES == 16) {
				wasm_v128_store64_lane(p + 2 * i * stride - 4, v[i], 0);
				wasm_v128_store64_lane(p + (2 * i + 1) * stride - 4, v[i], 1);
			} else {
				wasm_v128_store(p + i * stride - 4, v[i]);
			}
	} else if (changed) {
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			v[i] = rows[6 + i];
		NAME(turn_some)(v, 4);
		NAME(turn_some)(v, 4);
#pragma clang loop unroll(full)
		for (int i = 0; i < 4; i++)
			if (LANES == 16) {
				wasm_v128_store32_lane(p + 4 * i * stride - 2, v[i], 0);
				wasm_v128_store32_lane(p + (4 * i + 1) * stride - 2, v[i], 1);
				wasm_v128_store32_lane(p + (4 * i + 2) * stride - 2, v[i], 2);
				wasm_v128_store32_lane(p + (4 * i + 3) * stride - 2, v[i], 3);
			} else {
				wasm_v128_store64_lane(p + 2 * i * stride - 2, v[i], 0);
				wasm_v128_store64_lane(p + (2 * i + 1) * stride - 2, v[i], 1);
			}
	}
}

/* The sizes at some units along an edge. Those behind the picture don't count. */
INLINE uint32_t
NAME(some_sizes)(const uint8_t *p, int left)
{
	const uint32_t all = NAME(UNITS) == 4 ? wasm_i32x4_extract_lane(wasm_v128_load32_zero(p), 0) : p[0] | p[1] << 8;
	return left >= 4 ? all : all & ((1u << 8 * left) - 1);
}

/* The limits for the levels of some units. One without a level has that of the
 * unit in front of the edge, and without that, nothing changes. */
static void
NAME(find_limits)(const Decoder *d, Limits *l, const uint8_t *levels, int step, int back, uint32_t *sizes)
{
	uint32_t all[3] = { 0, 0, 0 };
	for (int i = 0; i < NAME(UNITS); i++) {
		const uint8_t *const p = levels + i * step;
		const int level = (*p ? *p : p[-back]) & 63;
		if (!level)
			*sizes &= ~(0xffu << 8 * i);
		for (int k = 0; k < 3; k++)
			all[k] |= (uint32_t) d->limits[level][k] << 8 * i;
	}
	l->inner = NAME(each_unit)(all[0], d->sequence->bits);
	l->all = NAME(each_unit)(all[1], d->sequence->bits);
	l->high = NAME(each_unit)(all[2], d->sequence->bits);
}

/* The edges of a plane in the current squares: all vertical ones, and then all
 * horizontal ones. */
static void
NAME(deblock_plane)(const Decoder *d, int plane)
{
	const Sequence *const q = d->sequence;
	const int chroma = plane > 0, half_w = chroma & q->half_w, half_h = chroma & q->half_h, stride = d->stride[plane] / (int) sizeof(Sample);
	const int columns = (((d->frame->coded_w + 3) >> 2) + half_w) >> half_w, top = d->top >> half_h;
	const int rows = smaller(d->square >> half_h, ((((d->frame->h + 3) >> 2) + half_h) >> half_h) - top), bits = q->bits;
	Sample *const pixels = (Sample *) d->pixels[plane];
	Limits l;
	for (int across = 0; across < 2; across++) {
		const int which = plane ? plane + 1 : across;
		const uint8_t *const levels = d->levels[which];
		if (!levels && !d->level[which])
			continue;
		uint32_t all = 0;
		NAME(find_limits)(d, &l, d->level + which, 0, 0, &all);
		if (!across)
			for (int x = 1; x < columns; x++) {
				const uint8_t *const edges = d->edge_columns[chroma] + x * SQUARE;
				for (int y = 0; y < rows; y += NAME(UNITS)) {
					uint32_t sizes = NAME(some_sizes)(edges + y, rows - y);
					if (sizes && levels)
						NAME(find_limits)(d, &l, levels + y * d->edge_stride + x, d->edge_stride, 1, &sizes);
					if (sizes)
						NAME(filter_turned)(pixels + y * 4 * stride + x * 4, stride, sizes, &l, chroma, bits);
				}
			}
		else
			for (int y = 0; y < rows; y++) {
				const uint8_t *const edges = d->edge_rows[chroma] + y * d->edge_stride;
				for (int x = 0; x < columns; x += NAME(UNITS)) {
					uint32_t sizes = NAME(some_sizes)(edges + x, columns - x);
					if (sizes && levels)
						NAME(find_limits)(d, &l, levels + y * d->edge_stride + x, 1, d->edge_stride, &sizes);
					if (sizes)
						NAME(filter_sizes)(pixels + y * 4 * stride + x * 4, stride, sizes, &l, chroma, bits);
				}
			}
	}
}
