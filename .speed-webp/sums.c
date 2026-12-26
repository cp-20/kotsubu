#define wasm_i32x4_and_low(a) wasm_v128_and(a, wasm_i32x4_const_splat(65535))
/* The least and the largest of 16 pixels in x, then of 16 in y: as bytes 0 and 8 */
#define ENDS(op, x, y) ({ \
		vec e_ = wasm_u8x16_##op(low_halves(x, y), high_halves(x, y)); \
		e_ = wasm_u8x16_##op(e_, wasm_i32x4_shuffle(e_, e_, 1, 0, 3, 2)); \
		e_ = wasm_u8x16_##op(e_, wasm_i16x8_shuffle(e_, e_, 1, 0, 3, 2, 5, 4, 7, 6)); \
		wasm_u8x16_##op(e_, wasm_u16x8_shr(e_, 8)); })

/* The squared errors of TM alone, where it is cut off */
STEP unsigned
tm_errors(const Large *p, const vec *source, int n)
{
	vec tm = wasm_i32x4_splat(0);
	for (int y = 0; y < n; y++) {
		const vec lift = wasm_i16x8_sub(p->row[y], p->corner);
		for (int i = 0; i < 2 * n; i++)
			tm = wasm_i32x4_add(tm, square(source[2 * n * y + i], clamp_pixels(wasm_i16x8_add(p->column[i], lift))));
	}
	return wasm_i32x4_extract_lane(sum_lanes(tm), 0);
}

INLINE vec
two_sums(vec a, vec b)
{
	return wasm_i32x4_add(wasm_i32x4_shuffle(a, b, 0, 2, 4, 6), wasm_i32x4_shuffle(a, b, 1, 3, 5, 7));
}

/* Squared errors of the four modes. The error of a prediction p for pixels s is the sum of s * s + p * (p - 2 * s), and
 * p depends on the column, the row, or on both: so sums of the columns and rows are enough. */
STEP vec
large_errors(const Large *p, const vec *source, int n)
PROMISE(
	needs((n == 2 || n == 4) && object(p, sizeof(Large)) && object(source, sizeof(vec) * 2 * n * n))
	writes()
)
{
	const vec ones = SPLAT16(1), zero = wasm_i32x4_splat(0);
	vec squares = zero, in_column[8] = { zero, zero, zero, zero, zero, zero, zero, zero }, in_row[4];
	for (int y = 0; y < n; y++) {
		vec row = zero;
		for (int i = 0; i < 2 * n; i++) {
			const vec s = source[2 * n * y + i];
			squares = wasm_i32x4_add(squares, wasm_i32x4_dot_i16x8(s, s));
			in_column[i] = wasm_i16x8_add(in_column[i], s);
			row = wasm_i16x8_add(row, s);
		}
		in_row[y] = row;
	}
	const vec corner = p->corner;
	vec ve = zero, he = zero, tm = zero, all = zero, above = zero, beside = zero;
	vec columns[2] = { zero, zero }, rows[2] = { zero, zero };
	const int shift = n == 4 ? 4 : 3;
	for (int k = 0; k < n / 2; k++) {
		/* Eight columns, then eight rows */
		const vec *const c = in_column + 4 * k;
		const vec s = wasm_i16x8_narrow_i32x4(two_sums(wasm_i32x4_dot_i16x8(c[0], ones), wasm_i32x4_dot_i16x8(c[1], ones)),
			two_sums(wasm_i32x4_dot_i16x8(c[2], ones), wasm_i32x4_dot_i16x8(c[3], ones)));
		const vec *const q = p->column + 4 * k;
		const vec x = wasm_i16x8_narrow_i32x4(wasm_i32x4_shuffle(wasm_i32x4_and_low(q[0]), wasm_i32x4_and_low(q[1]), 0, 2, 4, 6),
			wasm_i32x4_shuffle(wasm_i32x4_and_low(q[2]), wasm_i32x4_and_low(q[3]), 0, 2, 4, 6));
		ve = wasm_i32x4_add(ve, wasm_i32x4_dot_i16x8(x, wasm_i16x8_sub(wasm_i16x8_shl(x, shift), wasm_i16x8_shl(s, 1))));
		above = wasm_i32x4_add(above, wasm_i32x4_dot_i16x8(x, ones));
		const vec t = wasm_i16x8_add(low_halves(in_row[2 * k], in_row[2 * k + 1]), high_halves(in_row[2 * k], in_row[2 * k + 1]));
		const vec y = low_halves(p->row[2 * k], p->row[2 * k + 1]), lift = wasm_i16x8_sub(y, corner);
		he = wasm_i32x4_add(he, wasm_i32x4_dot_i16x8(y, wasm_i16x8_sub(wasm_i16x8_shl(y, shift), wasm_i16x8_shl(t, 1))));
		tm = wasm_i32x4_add(tm, wasm_i32x4_dot_i16x8(lift, wasm_i16x8_sub(wasm_i16x8_shl(lift, shift), wasm_i16x8_shl(t, 1))));
		beside = wasm_i32x4_add(beside, wasm_i32x4_dot_i16x8(lift, ones));
		all = wasm_i32x4_add(all, wasm_i32x4_dot_i16x8(t, ones));
		columns[k] = x;
		rows[k] = y;
	}
	if (n == 2) {
		columns[1] = columns[0];
		rows[1] = rows[0];
	}
	const vec x = wasm_u8x16_narrow_i16x8(columns[0], columns[1]), y = wasm_u8x16_narrow_i16x8(rows[0], rows[1]);
	const vec most = ENDS(max, x, y), least = ENDS(min, x, y);
	const int k = wasm_i16x8_extract_lane(corner, 0);
	const int cut = wasm_u8x16_extract_lane(most, 0) + wasm_u8x16_extract_lane(most, 8) - k > 255 || wasm_u8x16_extract_lane(least, 0) + wasm_u8x16_extract_lane(least, 8) < k;
	const vec both = add_lanes4(above, beside, all, zero), sums = add_lanes4(zero, tm, ve, he);
	const int dc = wasm_i16x8_extract_lane(p->dc, 0), sum = wasm_i32x4_extract_lane(both, 2);
	const int of_dc = dc * ((dc << 2 * shift) - 2 * sum);
	const int of_tm = wasm_i32x4_extract_lane(sums, 2) + 2 * wasm_i32x4_extract_lane(both, 0) * wasm_i32x4_extract_lane(both, 1);
	const vec result = wasm_i32x4_add(wasm_i32x4_add(sums, wasm_i32x4_make(of_dc, of_tm, 0, 0)), wasm_i32x4_splat(wasm_i32x4_extract_lane(sum_lanes(squares), 0)));
	return __builtin_expect(cut, 0) ? wasm_i32x4_replace_lane(result, 1, tm_errors(p, source, n)) : result;
}

