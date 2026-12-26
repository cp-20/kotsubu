INLINE vec
either(vec average, vec left, vec up, vec corner)
{
	return wasm_i16x8_relaxed_laneselect(wasm_u16x8_shr(wasm_i16x8_add(left, up), 1), paeth(left, up, corner), average);
}
#define STORE_FOURS(a, b, first, rest) \
	wasm_v128_store(a, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 0, 2, 4, 6), opaque)); \
	wasm_v128_store(b, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 1, 3, 5, 7), opaque))


INLINE void
mixed_down(Stairs *s, vec raw, vec lower_raw, vec above, const int high, const vec average, const vec lower_average)
{
	const vec up = high ? wasm_i64x2_shuffle(above, s->left, 1, 2) : low_halves(above, s->left);
	const vec lower_up = wasm_i64x2_shuffle(s->left, s->lower_left, 1, 2);
	s->left = wasm_i8x16_add(raw, either(average, s->left, up, s->corner));
	s->lower_left = wasm_i8x16_add(lower_raw, either(lower_average, s->lower_left, lower_up, s->lower_corner));
	s->corner = up;
	s->lower_corner = lower_up;
}


INLINE void
undo_mixed_rows(const PngReader *r, const uint8_t *row, const uint8_t *above,
	uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d, const vec average, const vec lower_average)
FOUR_ROWS(r, row, above, a, b, c, d)
{
	const int step = r->step, bytes = 4 * r->w;
	/* From a pixel to the one that is next in the row below it */
	const size_t down = r->stride - step;
	const vec none = wasm_i32x4_splat(0), wide = WIDE, order = r->order, opaque = r->opaque;
	const uint8_t *in = row;
	Stairs s = { none, none, none, none };
#ifdef CBMC
	PngStairs stairs = { 0 };
#endif
#define STAIRS() LOOP( \
	writes(x, in, whole(&s), whole(&stairs), bytes(a, bytes), bytes(b, bytes), bytes(c, bytes), bytes(d, bytes)) \
	keeps(x >= entered(x) && x <= bytes + 12 && x % 4 == 0 && together(in, row) && moved(in, row) == PNG_STEPS(r, x / 4)) \
	keeps(PNG_STAIRS(x, bytes)) \
	lessens(bytes + 12 - x) \
)
	for (int x = 0; x < bytes + 12;)
	STAIRS()
	{
		remember(in, row);
		if (x < 12 || x + 16 > bytes) {
#define PIXEL(k) (x >= 4 * (k) && x < bytes + 4 * (k) ? load_pixel(in + (k) * down) : none)
			const vec raw = zip_low32(PIXEL(0), PIXEL(1)), lower_raw = zip_low32(PIXEL(2), PIXEL(3));
#undef PIXEL
			const vec up = x < bytes ? load_pixel(above + x) : none;
			mixed_down(&s, pick(raw, wide), pick(lower_raw, wide), wasm_u16x8_extend_low_u8x16(up), 0, average, lower_average);
			const vec done = wasm_v128_or(wasm_u8x16_narrow_i16x8(s.left, s.lower_left), opaque);
			if (x < bytes)
				wasm_v128_store32_lane(a + x, done, 0);
			if (x >= 4 && x < bytes + 4)
				wasm_v128_store32_lane(b + x - 4, done, 1);
			if (x >= 8 && x < bytes + 8)
				wasm_v128_store32_lane(c + x - 8, done, 2);
			if (x >= 12)
				wasm_v128_store32_lane(d + x - 12, done, 3);
			x += 4;
			in += step;
			continue;
		}
		const int end = bytes;
		for (; x + 16 <= end; x += 16, in += 4 * step)
		STAIRS()
		{
			remember(in, row);
			const vec first = pick(wasm_v128_load(in), order), second = pick(wasm_v128_load(in + down), order);
			const vec third = pick(wasm_v128_load(in + 2 * down), order), last = pick(wasm_v128_load(in + 3 * down), order);
			const vec raw = zip_low32(first, second), more = zip_high32(first, second);
			const vec lower_raw = zip_low32(third, last), lower_more = zip_high32(third, last);
			const vec up = wasm_v128_load(above + x), up_low = wasm_u16x8_extend_low_u8x16(up), up_high = wasm_u16x8_extend_high_u8x16(up);
			mixed_down(&s, wasm_u16x8_extend_low_u8x16(raw), wasm_u16x8_extend_low_u8x16(lower_raw), up_low, 0, average, lower_average);
			const Stairs one = s;
			mixed_down(&s, wasm_u16x8_extend_high_u8x16(raw), wasm_u16x8_extend_high_u8x16(lower_raw), up_low, 1, average, lower_average);
			const Stairs two = s;
			mixed_down(&s, wasm_u16x8_extend_low_u8x16(more), wasm_u16x8_extend_low_u8x16(lower_more), up_high, 0, average, lower_average);
			const Stairs three = s;
			mixed_down(&s, wasm_u16x8_extend_high_u8x16(more), wasm_u16x8_extend_high_u8x16(lower_more), up_high, 1, average, lower_average);
			STORE_FOURS(a + x, b + x - 4, wasm_u8x16_narrow_i16x8(one.left, two.left), wasm_u8x16_narrow_i16x8(three.left, s.left));
			STORE_FOURS(c + x - 8, d + x - 12, wasm_u8x16_narrow_i16x8(one.lower_left, two.lower_left),
				wasm_u8x16_narrow_i16x8(three.lower_left, s.lower_left));
		}
	}
#undef STAIRS
#ifdef CBMC
	__CPROVER_assert(PNG_STAIRS(bytes + 12, bytes), "all four rows were written");
#endif
}

STEP void
four_mixed_rows(const PngReader *r, const uint8_t *row, const uint8_t *above, uint8_t *a, uint8_t *b, uint8_t *c, uint8_t *d)
{
#define IS(k) (row[(k) * r->stride - 1] == AVERAGE ? -1 : 0)
	undo_mixed_rows(r, row, above, a, b, c, d, wasm_i64x2_make(IS(0), IS(1)), wasm_i64x2_make(IS(2), IS(3)));
#undef IS
}
