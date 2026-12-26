// make-t4.mjs OUT [BITS=11]: tokens with entries of 4 bytes
import { readFileSync, writeFileSync } from "node:fs";
let t = readFileSync("native/zlib-reader.c", "utf8");
const o = { BITS: 11, ...Object.fromEntries(process.argv.slice(3).map(x => x.split("=")).map(([a, b]) => [a, +b])) };
const r = (a, b, n = 1) => { if (t.split(a).length !== n + 1) throw new Error(t.split(a).length - 1 + " times: " + a); t = t.replaceAll(a, () => b); };
r("TOKEN_BITS = 11,", `TOKEN_BITS = ${o.BITS},`);
if (o.BITS !== 11) r("LITLEN_ROOM = 294", "LITLEN_ROOM = 2048");
r("TOKEN_BYTES = 16,", "TOKEN_BYTES = 15, FIT_ROOM = 16,");
r("[TOKEN_BITS][TOKEN_BYTES]", "[TOKEN_BITS][FIT_ROOM]");
r("(TOKEN_BYTES - 1)", "(FIT_ROOM - 1)", 3 + 1);
r("enum { RARE = 1 << 6, WORDS = 1 << 7, END = 1 << 8, LONG = 2 << 8, KINDS = 3 << 8 };", "enum { RARE = 1 << 6, END = 1 << 7, LONG = 2 << 7, KINDS = 3 << 7, WORDS = 1 << 30, START_AT = 11, VALUE_AT = 16 };");
r("static uint64_t tokens[(1 << TOKEN_BITS) + 2]", "static uint32_t tokens[(1 << TOKEN_BITS) + 4]");
r("enum { TOKEN_SCALE = 3 };", "enum { TOKEN_SCALE = 2 };");
r("INLINE uint64_t\ntoken(", "INLINE uint32_t\ntoken(");
r(`	return flags | (bits + extra) | length << 8 | ((1u << extra) - 1) << 16 |
		(uint64_t) (bits + TOKEN_SCALE) << 32 | (uint64_t) value << 48;`, `	return (flags & RARE) | (bits + extra) | length << 7 | (flags & WORDS ? 0 : bits + TOKEN_SCALE) << START_AT | value << VALUE_AT;`);
r("#define LITLEN_LINK(start, bits) (RARE | LONG | (uint64_t) (start) << 16 | (uint64_t) (bits) << 32)", "#define LITLEN_LINK(start, bits) (RARE | LONG | (uint32_t) (start) << VALUE_AT | (uint32_t) (bits) << START_AT)");
r("((1u << ((first) >> 32 & 31)) - 1)))", "((1u << ((first) >> START_AT & 31)) - 1)))");
// The loop
r("i64.load %[tokens]", "i64.load32_u %[tokens]");
const from = t.indexOf("#define PUT_TOKEN() do { \\\n	uint32_t extra_, from_; \\"), to = t.indexOf("#endif", from);
t = t.slice(0, from) + `#define PUT_TOKEN() do { \\
	uint32_t from_; \\
	uint64_t next_; \\
	__asm__ volatile( \\
		GET "%[bits]\\n" GET "%[entry]\\ni64.shr_u\\n" SET "%[next]\\n" \\
		GET "%[at]\\ni32.const %[value]\\ni32.add\\n" \\
		GET "%[out]\\n" GET "%[at]\\ni32.load16_u %[value]\\ni32.sub\\n" \\
		GET "%[bits]\\n" GET "%[next]\\ni64.const -4\\ni64.and\\n" GET "%[entry]\\ni64.shl\\ni64.xor\\ni32.wrap_i64\\n" \\
		GET "%[entry]\\ni32.wrap_i64\\ni32.const 11\\ni32.shr_u\\ni32.shr_u\\ni32.sub\\n" \\
		GET "%[entry]\\ni32.wrap_i64\\ni32.const 0xf800\\ni32.and\\ni32.eqz\\ni32.select\\n" SET "%[from]\\n" \\
		GET "%[next]\\n" SET "%[bits]\\n" \\
		GET "%[out]\\n" GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n" \\
		GET "%[entry]\\ni32.wrap_i64\\ni32.const 7\\ni32.shr_u\\ni32.const 15\\ni32.and\\n" GET "%[out]\\ni32.add\\n" SET "%[out]\\n" \\
		GET "%[have]\\n" GET "%[entry]\\ni64.sub\\n" SET "%[have]\\n" \\
		: [bits] "+r"(bits), [have] "+r"(have), [out] "+r"(out), [next] "=&r"(next_), [from] "=&r"(from_) \\
		: [entry] "r"(entry), [at] "r"(at), [value] "i"((const uint8_t *) tokens + 2) \\
		: "memory"); \\
} while (0)
` + t.slice(to);
r("#define EXTRA_OF(entry) ((uint32_t) bits >> ((entry) >> 32 & 31) & (uint32_t) (entry) >> 16)", "#define EXTRA_OF(entry) (((uint32_t) bits & ((4u << ((entry) & 63)) - 1)) >> ((entry) >> START_AT & 31))");
r("if (checked && !(entry & WORDS) & ((entry >> 48) + EXTRA_OF(entry) > (size_t) (out - buffer))) {", "if (checked && !!(entry & 31 << START_AT) & ((entry >> VALUE_AT) + EXTRA_OF(entry) > (size_t) (out - buffer))) {");
r("unsigned length = (entry >> 48) + EXTRA_OF(entry);\n		if (__builtin_expect(!(entry >> 48), 0)) {", "unsigned length = (entry >> VALUE_AT) + EXTRA_OF(entry);\n		if (__builtin_expect(!(entry >> VALUE_AT) || entry & LONG, 0)) {");
t = t.replaceAll('#include "', '#include "../native/');
writeFileSync(process.argv[2], t);
