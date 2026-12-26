import { readFileSync, writeFileSync } from "node:fs";
import { execSync } from "node:child_process";
const old = f => execSync("git show HEAD:" + f, { maxBuffer: 1 << 28 }).toString();
const between = (t, a, b) => { const i = t.indexOf(a), j = t.indexOf(b, i); if (i < 0 || j < 0 || t.indexOf(a, i + 1) >= 0) throw new Error("between " + a); return [i, j]; };
const swap = (t, a, b, by) => { const [i, j] = between(t, a, b); return t.slice(0, i) + by + t.slice(j); };
const one = (t, a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length + " " + a); return t.replace(a, () => b); };
let f = "native/png-reader.c", t = readFileSync(f, "utf8"), h = old(f);
const from = "/* Can the next two rows be decoded together", to = "/* Are these 64 bytes different?";
const [i, j] = between(h, from, to);
t = swap(t, from, to, h.slice(i, j) + `#ifdef CBMC
#define four_average_rows(...) PNG_FOUR(four_average_rows, 0, __VA_ARGS__)
#define four_paeth_rows(...) PNG_FOUR(four_paeth_rows, 1, __VA_ARGS__)
#define hide_key(...) PNG_HIDE_NEXT(__VA_ARGS__)
#else
#define PNG_BATCH
#endif
/* Decode the next four rows at the same time, if all of them are there and have the same filter.
 * It has to be Paeth or the average, and they need places next to each other. */
STEP int
decode_four(const PngReader *r PNG_BATCH)
PROMISE(
	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_PIXELS(r) && PNG_PLACES(r))
	needs(r->direct && r->left >= r->stride && r->out - r->row >= r->stride && r->window[r->row] >= AVERAGE)
	needs(!r->again && object(batch, sizeof(PngBatch)))
	writes(*batch, whole(r->pixels))
	gives(!returned || (r->left >= 4 * r->stride && r->out - r->row >= 4 * r->stride && PNG_ROOM_FOR(r, 4) && r->window[r->row] >= 3))
	gives(PNG_FOUR_STORED(r, batch, returned, before))
)
{
	const uint8_t *const row = r->window + r->row, *const in = row + 1;
	const size_t stride = r->stride;
	const unsigned place = next_place(r);
	if (r->left < 4 * stride || r->out - r->row < 4 * stride || (r->ring && place > PNG_ROWS - 4) ||
		row[stride] != row[0] || row[2 * stride] != row[0] || row[3 * stride] != row[0])
		return 0;
	const uint8_t *const above = r->y ? pixel_row(r, r->newest) : r->zeros;
	uint8_t *const a = pixel_row(r, place), *const b = pixel_row(r, place + 1);
	uint8_t *const c = pixel_row(r, place + 2), *const d = pixel_row(r, place + 3);
#ifdef CBMC
	const unsigned slot = png_next_slot(r);
	int restored = 0, hidden = 0;
#endif
	if (row[0] == PAETH)
		four_paeth_rows(r, in, above, a, b, c, d);
	else
		four_average_rows(r, in, above, a, b, c, d);
	if (r->keyed) {
		hide_key(r, a);
		hide_key(r, b);
		hide_key(r, c);
		hide_key(r, d);
	}
#ifdef CBMC
	__CPROVER_assert(restored == 4 && hidden == (r->keyed ? 4 : 0), "each of the four rows received its pixels and the key");
#endif
	return 1;
}
#ifdef CBMC
#undef four_average_rows
#undef four_paeth_rows
#undef hide_key
#endif

`);
t = one(t, `#define decode_rows(...) PNG_DECODE(__VA_ARGS__)
#ifndef PNG_IN_RING
#define PNG_IN_RING (r->ring)
#endif
#else
#define PNG_BATCH
#endif`, `#define decode_rows(...) PNG_DECODE(__VA_ARGS__)
#define decode_four(...) PNG_DECODE_FOUR(__VA_ARGS__)
#ifndef PNG_IN_RING
#define PNG_IN_RING (r->ring)
#endif
#endif`);
t = one(t, `			rows = decode_rows(r);`, `			rows = pairs && decode_four(r) ? 4 : decode_rows(r);`);
t = one(t, `#undef decode_rows\n`, `#undef decode_rows\n#undef decode_four\n`);
writeFileSync(f, t);

f = "native/proofs/memory/png-rows.h"; t = readFileSync(f, "utf8"); h = old(f);
// Everything from the arguments of the row proofs on is as it was, except for what follows.
const part = "/* Arguments at the boundary of the row proofs.";
t = t.slice(0, t.indexOf(part)) + h.slice(h.indexOf(part));
t = one(t, `/* Reserve both places before looking for the second filter. */`, `/* Reserve both places before looking for the second filter. Four rows only go together if they
 * are already there, so nothing waits for them. */`);
t = one(t, `/* A row consists of the bytes behind`, `/* Four rows at the same time. For the arbitrary byte png_held, only the last one that includes it
 * counts, like for the others. Its value is taken as soon as this row is complete. */
#define PNG_NOTE(k, p) do { if (PNG_TOUCHES(r, slot + (k))) PNG_REMEMBER(slot + (k), PNG_GET(r, p)); } while (0)
#define PNG_FOUR(call, paeth_, reader, data, up, first_, second_, third_, last_) do { \\
	const PngReader *const r_ = (reader); \\
	const uint8_t *const p_ = (data), *const up_ = (up); \\
	uint8_t *const a_ = (first_), *const b_ = (second_), *const c_ = (third_), *const d_ = (last_); \\
	__CPROVER_assert(r_ == r && r->direct && !restored && p_ == r->window + r->row + 1 && \\
		up_ == (r->y ? PNG_PIXEL_AT(r, r->newest) : r->zeros), "the next payload and its row above"); \\
	__CPROVER_assert(a_ == PNG_PIXEL_AT(r, slot) && b_ == PNG_PIXEL_AT(r, slot + 1) && c_ == PNG_PIXEL_AT(r, slot + 2) && \\
		d_ == PNG_PIXEL_AT(r, slot + 3), "the next four slots"); \\
	__CPROVER_assert(p_[-1] >= 3 && p_[r->stride - 1] == p_[-1] && p_[2 * r->stride - 1] == p_[-1] && p_[3 * r->stride - 1] == p_[-1] && \\
		(p_[-1] == 4) == (paeth_), "four successive rows with the same filter"); \\
	call(r_, p_, up_, a_, b_, c_, d_); \\
	PNG_NOTE(0, a_); \\
	PNG_NOTE(1, b_); \\
	PNG_NOTE(2, c_); \\
	PNG_NOTE(3, d_); \\
	restored = 4; \\
} while (0)
#define PNG_HIDE_NEXT(reader, dest) do { \\
	const PngReader *const r_ = (reader); \\
	uint8_t *const dst_ = (dest); \\
	__CPROVER_assert(r_ == r && hidden < restored && dst_ == PNG_PIXEL_AT(r, slot + hidden), "apply the key once in each slot"); \\
	hide_key(r_, dst_); \\
	PNG_NOTE(hidden, dst_); \\
	hidden++; \\
} while (0)
#define PNG_FOUR_STORED(r, b, done, old) ( \\
	((done) && (b)->wrote && (b)->slot - NEXT_PLACE(r) < 4 && PNG_TOUCHES(r, (b)->slot) && \\
		whichever(png_held, (int) (r)->last + 4 * (r)->full_w, (uint32_t) png_component >= 4 * (r)->w || \\
			PNG_OFFSET(r, (b)->slot) + png_component != png_held || (r)->pixels[png_held] == (b)->value)) || \\
	((b)->wrote == old((b)->wrote) && (b)->slot == old((b)->slot) && (b)->value == old((b)->value) && \\
		PNG_KEEPS_BYTE((r)->pixels, (r)->last + 4 * (r)->full_w, 0, old)))

/* A row consists of the bytes behind`);
t = one(t, `two of each, and cannot wrap around in the ring. */`, `two of each, and cannot wrap around in the ring. Four rows are two pairs. */`);
t = one(t, `/* Keep the entire pending payload as well as the history.`, `#define PNG_DECODE_FOUR(reader) ({ \\
	const PngReader *const r_ = (reader); \\
	__CPROVER_assert(r_ == r && PNG_SAYS(r) && !r->again, "no new slot after a pending copy"); \\
	const int done_ = decode_four(r_, batch); \\
	if (done_) { \\
		__CPROVER_assert(png_says_may_decode(r->said, 2, r->direct, r->ring), "the bytes and the room for the first pair"); \\
		PNG_READS(r); \\
		r->said = png_says_decode(r->said, 2, r->direct); \\
		__CPROVER_assert(png_says_may_decode(r->said, 2, r->direct, r->ring), "the bytes and the room for the second pair"); \\
		PNG_READS(r); \\
		r->said = png_says_decode(r->said, 2, r->direct); \\
	} \\
	done_; \\
})

/* Keep the entire pending payload as well as the history.`);
writeFileSync(f, t);
f = "native/test/passes.txt"; t = readFileSync(f, "utf8"); writeFileSync(f, one(t, "    decode_rows: 1 pixels + 65536\n", ""));
