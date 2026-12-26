// Versions of native/gif-lzw.h that leave something out, to see what it costs: variants.mjs OUT
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
const out = process.argv[2]; mkdirSync(out, { recursive: true });
const old = readFileSync("native/gif-lzw.h", "utf8").replace(/#include "(\w)/g, '#include "$1');
const put = (name, ...edits) => { let t = old; for (const [a, b] of edits) { if (t.split(a).length !== 2) throw new Error(name + ": " + a); t = t.replace(a, () => b); } writeFileSync(`${out}/${name}.h`, t); };
const copyFirst = "	const vec start = lzw_copy_first(out, to, from, end);\n", isLong = "	if (__builtin_expect(size > LZW_SHORT, 0)) {\n", behind = "	wasm_v128_store8_lane(out + to + size, start, 0);\n", entry = "	lzw_table[entry] = LZW_ENTRY(to, size + 1);\n	wasm";
const copyCall = "		lzw_copy(out, to, from, size, end);\n";
const oneOnly = (a, b) => [a, b];
put("base"); put("same");
// Only the first 32 pixels of long strings: no branch for them, no copies of more
put("nolong", [isLong, "	if (0) {\n"]);
// The branches for long strings stay, but copy nothing: the last test is whether they fit
put("longempty", [copyCall, "\t\t__asm__ volatile(\"\");\n"]);
// No pixels at all: codes, table, sum of the lengths
put("nopixels", [isLong, "	if (0) {\n"], [copyFirst, "	(void) from;\n"], [behind, ""]);
// Stores and loads of pixels, but the source is always old and in the first cache (the front of the room, 288 bytes)
put("oldsource", [isLong, "	if (0) {\n"], [copyFirst, "	const vec start = lzw_copy_first(out, to, from & 255, end);\n"]);
// The source is where it was, but 1024 pixels before: never one of the stores that are still on their way (nearly the same misses of the cache)
put("farsource", [isLong, "	if (0) {\n"], [copyFirst, "	const vec start = lzw_copy_first(out, to, from > 1400 ? from - 1024 : from & 255, end);\n"]);
put("nearsource", [isLong, "	if (0) {\n"], [copyFirst, "	const vec start = lzw_copy_first(out, to, from > 1400 ? from - 0 : from & 255, end);\n"]);
put("nobehind", [behind, ""]);
// Only 16 pixels for each string
put("half", [isLong, "	if (0) {\n"], [copyFirst, "	const vec start = lzw_load(out, from, end); lzw_store(out, to, start, to, from, end);\n"]);
