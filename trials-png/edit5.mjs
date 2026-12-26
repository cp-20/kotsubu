import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.c", [`#define STORE_FOURS(a, b, first, rest) do { \\
	wasm_v128_store(a, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 0, 2, 4, 6), opaque)); \\
	wasm_v128_store(b, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 1, 3, 5, 7), opaque)); \\
} while (0)`, `#define STORE_FOURS(a, b, first, rest) \\
	wasm_v128_store(a, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 0, 2, 4, 6), opaque)); \\
	wasm_v128_store(b, wasm_v128_or(wasm_i32x4_shuffle(first, rest, 1, 3, 5, 7), opaque))`]);
