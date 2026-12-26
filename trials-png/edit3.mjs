import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.c", [`/* Which bits occur in the next 16 pixels of RGBA differences? */
INLINE vec
any_raw(const uint8_t *p)
PROMISE(needs(object(p, 64)) writes())
{
	const vec a = wasm_v128_or(wasm_v128_load(p), wasm_v128_load(p + 16));
	const vec b = wasm_v128_or(wasm_v128_load(p + 32), wasm_v128_load(p + 48));
	return wasm_v128_or(a, b);
}`, `/* Which bits occur in the next 16 differences of RGB or RGBA pixels? */
INLINE vec
any_raw(const uint8_t *p, const int step)
PROMISE(needs((step == 3 || step == 4) && object(p, 16 * step)) writes())
{
	const vec a = wasm_v128_or(wasm_v128_load(p), wasm_v128_load(p + 16)), b = wasm_v128_load(p + 32);
	return wasm_v128_or(a, step == 4 ? wasm_v128_or(b, wasm_v128_load(p + 48)) : b);
}`], [`any_raw(in + 4), any_raw(second)`, `any_raw(in + 4, 4), any_raw(second, 4)`]);
