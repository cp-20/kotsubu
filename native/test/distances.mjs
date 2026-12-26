// Compare the lists that the proofs about C code use with those in the definition of a lossless WebP file: near pixels, and
// the order in which a file has the 19 lengths of its first code.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (path, list, pair) => [...readFileSync(new URL(path, import.meta.url), "utf8").match(list)[1].matchAll(pair)].map(m => m.slice(1).map(Number));
const lean = read("../proofs/Spec/Vp8l.lean", /def distanceMap[^[]*\[([^\]]*)\]/, /\((-?\d+), *(-?\d+)\)/g);
const c = read("../proofs/memory/distances.h", /nearby_pixels\[120\]\[2\] = \{([^;]*);/, /\{ (-?\d+), (-?\d+) \}/g);
assert.equal(lean.length, 120);
assert.deepEqual(c, lean);
const numbers = (path, list) => readFileSync(new URL(path, import.meta.url), "utf8").match(list)[1].split(",").map(Number);
const order = numbers("../proofs/Spec/Vp8l.lean", /def kCodeLengthCodeOrder[^[]*\[([^\]]*)\]/);
const places = numbers("../proofs/memory/vp8l-lengths.h", /length_places\[19\] = \{([^}]*)\}/);
assert.equal(order.length, 19);
assert.deepEqual(places, order.map((_, symbol) => order.indexOf(symbol)));
console.log("distances: the proofs and the definition have the same 120 pixels and the same order of lengths");
