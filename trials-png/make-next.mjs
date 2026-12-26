// make-next.mjs OUT [DIST=11] [PAIRS=1] [FITS=1]: a length alone is a token, and its distance is the next one, without a branch
import { readFileSync, writeFileSync } from "node:fs";
let t = readFileSync("native/zlib-reader.c", "utf8");
const o = { DIST: 11, FITS: 1, ...Object.fromEntries(process.argv.slice(3).map(x => x.split("=")).map(([a, b]) => [a, +b])) };
const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length + " " + a); t = t.replace(a, () => b); };
r("enum { RARE = 1 << 6, WORDS = 1 << 7,", "enum { NEXT = 1 << (TOKEN_BITS + 3), FAR_BITS = " + o.DIST + ",\n	RARE = 1 << 6, WORDS = 1 << 7,");
r("static uint64_t tokens[(1 << TOKEN_BITS) + 2]", "static uint64_t tokens[(1 << TOKEN_BITS) + (1 << FAR_BITS) + 2]");
// Lengths of up to 16 bytes
r("			tokens[code & mask] = token(RARE, bits, extra, least, 0);\n", "			tokens[code & mask] = token(least + (1u << extra) - 1 <= TOKEN_BYTES ? WORDS | NEXT : RARE, bits, extra, least, 0);\n");
if (!o.FITS) r("			put_matches(bits, first);\n", "");
r("/* Build the tables for the block of this reader. Returns 0", `STEP void
build_far(void)
{
	uint64_t *const far = tokens + (1 << TOKEN_BITS);
	unsigned code = 0;
	far[0] = RARE;
	for (int bits = 1; bits <= FAR_BITS; bits++) {
		copy_behind(far, sizeof(*far) << (bits - 1));
		for (int i = distance_end[bits - 1]; i < distance_end[bits]; i++) {
			const uint32_t entry = distances[distance_symbol[i] & (DISTANCES - 1)];
			const unsigned distance = entry >> 13 & 0x7fff;
			far[code & ((1 << bits) - 1)] = entry & STOP || distance < 16 ? RARE : token(0, bits, entry >> 28, distance, 0);
			code = next_code(code, 1u << bits);
		}
		for (unsigned c = code; bits == FAR_BITS && distance_end[bits] < distance_end[MAX_BITS] && c < 1u << bits; c++) {
			far[c] = RARE;
			c = next_code(c, 1u << bits) - 1;
			if (c + 1 >= 1u << bits) break;
		}
	}
}

/* Build the tables for the block of this reader. Returns 0`);
r("	const unsigned litlen = build_tokens();\n", "	const unsigned litlen = build_tokens();\n	build_far();\n");
// The loop
r(`#define LOOK_AT_TOKEN() __asm__ volatile( \\
	GET "%[bits]\\ni32.wrap_i64\\ni32.const %[mask]\\ni32.and\\n" TEE "%[at]\\ni64.load %[tokens]\\n" SET "%[entry]\\n" \\
	: [at] "=r"(at), [entry] "=r"(entry) \\
	: [bits] "r"(bits), [mask] "i"(((1 << TOKEN_BITS) - 1) << TOKEN_SCALE), [tokens] "i"(tokens))`, o.DIST === 11 ? `#define LOOK_AT_TOKEN() __asm__ volatile( \\
	GET "%[bits]\\ni32.wrap_i64\\ni32.const %[mask]\\ni32.and\\n" GET "%[entry]\\ni32.wrap_i64\\ni32.const %[next]\\ni32.and\\ni32.or\\n" TEE "%[at]\\ni64.load %[tokens]\\n" SET "%[entry]\\n" \\
	: [at] "=r"(at), [entry] "+r"(entry) \\
	: [bits] "r"(bits), [mask] "i"(((1 << TOKEN_BITS) - 1) << TOKEN_SCALE), [next] "i"(NEXT), [tokens] "i"(tokens))` : `#define LOOK_AT_TOKEN() __asm__ volatile( \\
	GET "%[bits]\\ni32.wrap_i64\\ni32.const %[far]\\ni32.const %[mask]\\n" GET "%[entry]\\ni32.wrap_i64\\ni32.const %[next]\\ni32.and\\n" TEE "%[at]\\ni32.select\\ni32.and\\n" GET "%[at]\\ni32.or\\n" TEE "%[at]\\ni64.load %[tokens]\\n" SET "%[entry]\\n" \\
	: [at] "=&r"(at), [entry] "+r"(entry) \\
	: [bits] "r"(bits), [mask] "i"(((1 << TOKEN_BITS) - 1) << TOKEN_SCALE), [far] "i"(((1 << FAR_BITS) - 1) << TOKEN_SCALE), [next] "i"(NEXT), [tokens] "i"(tokens))`);
r(`	uint32_t extra_, from_; \\
	__asm__ volatile(`, `	uint32_t extra_, from_; \\
	const uint32_t is_length_ = (int32_t) ((uint32_t) entry << (31 - TOKEN_BITS - 3)) >> 31, had_ = pending; \\
	__asm__ volatile(`);
r(`		: "memory"); \\
} while (0)
#endif`, `		: "memory"); \\
	pending = (*(const uint16_t *) ((const uint8_t *) tokens + 6 + at) + extra_) & is_length_; \\
	out += had_; \\
} while (0)
#endif`);
r("	uint32_t at;\n", "	uint32_t at, pending = 0;\n");
r("	rare:\n		FILL();\n		unsigned length = (entry >> 48) + EXTRA_OF(entry);\n		if (__builtin_expect(!(entry >> 48), 0)) {", "	rare:\n		FILL();\n		unsigned length = (entry >> 48) + EXTRA_OF(entry);\n		if (pending) {\n			length = pending;\n			pending = 0;\n		}\n		else if (__builtin_expect(!(entry >> 48), 0)) {");
r("				*out++ = symbol >> 8;\n				DROP(symbol & 63);\n", "				*out++ = symbol >> 8;\n				DROP(symbol & 63);\n				entry = 0;\n");
const part = t.slice(t.indexOf("		uint32_t symbol = distance_at(bits"), t.indexOf("		out += length;\n	}\n	remember(out, buffer);\n") + "		out += length;\n".length);
r("		out += length;\n	}\n	remember(out, buffer);\n", "		out += length;\n		entry = 0;\n	}\n	if (pending && how == FINE) do {\n		FILL();\n		const unsigned length = pending;\n" + part + "	} while (0);\n	remember(out, buffer);\n");
t = t.replaceAll('#include "', '#include "../native/');
writeFileSync(process.argv[2], t);
