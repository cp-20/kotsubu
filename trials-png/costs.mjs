// costs.mjs: writes variants of the reader. "events" counts what its loop does; the others leave parts of the work out.
import { readFileSync, writeFileSync } from "node:fs";
const src = readFileSync("native/zlib-reader.c", "utf8").replaceAll('#include "', '#include "../native/');
const make = (name, changes) => { let t = src; for (const [a, b] of changes) { if (t.split(a).length !== 2) throw new Error(`${name}: ${t.split(a).length - 1} times ${a}`); t = t.replace(a, () => b); } writeFileSync(`trials-png/${name}.c`, t); };
const copying = 'GET "%[out]\\n" GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', far = ["		copy(out - distance, distance, length);\n		out += length;\n	}\n	remember", "		out += length;\n	}\n	remember"];
const lines = src.slice(src.indexOf('		GET "%[bits]\\ni32.wrap_i64\\n" GET "%[at]\\ni32.load %[start]')), extra = lines.slice(0, lines.indexOf('		GET "%[bits]\\n" GET "%[entry]\\ni64.shr_u')), from = lines.slice(lines.indexOf('		GET "%[at]\\ni32.const %[value]'), lines.indexOf('		GET "%[out]\\n" GET "%[from]'));
make("noload", [['GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', 'GET "%[at]\\nv128.load %[value]:p2align=0\\nv128.store 0:p2align=0\\n"']]);
// The address is still computed, but nothing is loaded; or the load is always from the first cache
make("splat", [['GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', 'GET "%[from]\\ni32x4.splat\\nv128.store 0:p2align=0\\n"']]);
make("hot", [['GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', 'GET "%[from]\\ni32.const 0x3f0\\ni32.and\\nv128.load %[value]:p2align=0\\nv128.store 0:p2align=0\\n"']]);
make("nostore", [[copying, '""']]);
make("nocopy", [far]);
make("chain", [[copying, '""'], [extra, '		"i32.const 0\\n" SET "%[extra]\\n" \\\n'], [from, '		"i32.const 0\\n" SET "%[from]\\n" \\\n'], far]);
const n = (k, by = 1) => `events[${k}] += ${by}`;
make("events", [['enum {\n	TOKEN_BITS', 'static double events[16];\n__attribute__((used, export_name("events_of"))) double *events_of(void) { return events; }\nenum {\n	TOKEN_BITS'],
    ["		PUT_TOKEN()\n", `		${n(0)}; if (entry & WORDS) { ${n(1)}; if ((entry >> 8 & 31) > 1) ${n(2)}; } else { const unsigned d_ = (entry >> 48) + EXTRA_OF(entry); ${n(3)}; if (d_ < 48) ${n(4)}; } \\\n		PUT_TOKEN()\n`],
    ["	rare:\n", `	rare:\n		${n(5)};\n`], ["			if ((int32_t) symbol < 0) {\n", `			if ((int32_t) symbol < 0) {\n				${n(6)};\n`],
    ["		copy(out - distance, distance, length);\n		out += length;\n	}\n	remember", `		if (length > 16) ${n(7)}; if (length > 64) ${n(8)}; if (distance < 16) ${n(9)}; ${n(10, "length")};\n		copy(out - distance, distance, length);\n		out += length;\n	}\n	remember`],
    ["	const unsigned litlen = build_tokens();", `	${n(11)};\n	const unsigned litlen = build_tokens();`]]);
