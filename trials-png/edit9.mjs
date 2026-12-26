import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.h", [`/* Some rows are done since the start of a call`, `#define PNG_ROOM_FOR_FOUR(r) (!(r)->again && (r)->direct && (!(r)->ring || !(r)->waiting || (r)->newest < PNG_ROWS - 4))
/* Some rows are done since the start of a call`]);
change("native/png-reader.c", [`#define hide_key(...) PNG_HIDE_NEXT(__VA_ARGS__)
#else
#define PNG_BATCH
#endif
/* Decode the next four rows at the same time, if all of them are there and have the same filter.
 * It has to be Paeth or the average, and they need places next to each other. */`, `#define hide_key(...) PNG_HIDE_NEXT(__VA_ARGS__)
#ifndef PNG_IS_PAETH
#define PNG_IS_PAETH (r->window[r->row] == PAETH)
#endif
#ifndef PNG_HAS_KEY
#define PNG_HAS_KEY (r->keyed)
#endif
#else
#define PNG_BATCH
#endif
/* Decode the next four rows at the same time, if all of them are there and have the same filter.
 * It has to be Paeth or the average, and they need places next to each other.
 * Proof: cases PNG_IS_PAETH PNG_HAS_KEY */`],
[`	needs(!r->again && object(batch, sizeof(PngBatch)))`, `	needs(!r->again && object(batch, sizeof(PngBatch)))
	needs((r->window[r->row] == PAETH) == !!PNG_IS_PAETH && !r->keyed == !PNG_HAS_KEY)`],
[`PNG_ROOM_FOR(r, 4) && r->window[r->row] >= 3))`, `PNG_ROOM_FOR_FOUR(r) && r->window[r->row] >= AVERAGE))`]);
let f = "native/proofs/memory/png-rows.h", t = readFileSync(f, "utf8");
const i = t.indexOf("/* Four rows at the same time. For the arbitrary byte"), j = t.indexOf("#define PNG_FOUR(call");
t = t.slice(0, i) + `/* Four rows at the same time. For the arbitrary byte png_held, only the last one that includes it
 * counts, like for the others. Its value is taken as soon as this row is complete. If it isn't
 * component png_component there, PNG_LAST_STORE says nothing about the value. */
#define PNG_NOTE(k) do { if (PNG_TOUCHES(r, slot + (k))) PNG_REMEMBER(slot + (k), \\
	png_held < (int) (r)->last + 4 * (r)->full_w ? (r)->pixels[png_held] : 0); } while (0)
/* The cases of the proof leave out the calls that they can't reach. */
` + t.slice(j);
writeFileSync(f, t);
change(f, [`	call(r_, p_, up_, a_, b_, c_, d_); \\
	PNG_NOTE(0, a_); \\
	PNG_NOTE(1, b_); \\
	PNG_NOTE(2, c_); \\
	PNG_NOTE(3, d_); \\
	restored = 4; \\`, `	__CPROVER_assert(!!PNG_IS_PAETH == (paeth_), "the case for this filter"); \\
	if (!!PNG_IS_PAETH == (paeth_)) { \\
		call(r_, p_, up_, a_, b_, c_, d_); \\
		if (PNG_TOUCHES(r, slot + 3)) PNG_NOTE(3); \\
		else if (PNG_TOUCHES(r, slot + 2)) PNG_NOTE(2); \\
		else if (PNG_TOUCHES(r, slot + 1)) PNG_NOTE(1); \\
		else PNG_NOTE(0); \\
		restored = 4; \\
	} \\`], [`	hide_key(r_, dst_); \\
	PNG_NOTE(hidden, dst_); \\
	hidden++; \\`, `	__CPROVER_assert(PNG_HAS_KEY, "the case with a key"); \\
	if (PNG_HAS_KEY) { \\
		hide_key(r_, dst_); \\
		PNG_NOTE(hidden); \\
		hidden++; \\
	} \\`]);
change("native/proofs/memory/faults.c", [`int
bad_png_last_four(const PngReader *r)
PNG_RESERVE(r)
{
	return r->newest == 4 && r->waiting == 1 && r->direct && !r->again ? 4 : 0;
}`, `int
bad_png_last_four(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->ring && PNG_WAITING(r))
	writes() gives(!returned || PNG_ROOM_FOR_FOUR(r))
)
{
	return r->newest == 4 && r->waiting == 1 && r->direct && !r->again;
}`]);
