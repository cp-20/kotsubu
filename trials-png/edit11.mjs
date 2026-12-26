import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.c", ["Proof: cases PNG_IS_PAETH PNG_HAS_KEY */", "Proof: cases PNG_IS_PAETH PNG_HAS_KEY; no-tables */"],
 ["Proof: cases PNG_IN_RING */", "Proof: cases PNG_IN_RING; no-tables; separate */"],
 ["	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_PIXELS(r) && PNG_PLACES(r))\n", "	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_LINES(r) && PNG_PIXELS(r) && PNG_PLACES(r))\n"]);
change("native/png-reader.h", [`#define PNG_WAITING(r) ((r)->again <= PNG_AGAIN && (!(r)->ring ? !(r)->again : (`, `/* On a canvas, no row leaves its place. The counter can't overflow: a row has more than one byte, so the sum with
 * the bytes that are left never grows. */
#define PNG_WAITING(r) ((r)->again <= PNG_AGAIN && (!(r)->ring ? !(r)->again && (r)->waiting + (uint64_t) (r)->left <= 1u << 31 : (`]);
