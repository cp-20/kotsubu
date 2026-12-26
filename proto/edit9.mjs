import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate-blocks.h', [['	writes(b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))\n	gives(!returned || FLUSHED(&b->bits))', '	writes(b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))\n	gives(b->counted == b->literal_count && b->listed == b->count)\n	gives(!returned || FLUSHED(&b->bits))']])
change('native/png-writer.c', [
	['	for (int i = 0; i < rows; i++) COUNTS(i, rows, seen, whole(pairs)) {\n', `	for (int i = 0; i < rows; i++)
	LOOP(
		writes(i, seen, whole(pairs))
		keeps(i >= 0 && i <= rows && seen.plain <= (uint64_t) i << 32 && seen.filtered <= (uint64_t) i << 32)
		lessens(rows - i)
	) {
`],
	['1024ull * seen.known / (seen.new_ones + LEAST_SEEN)', '1024 * (uint64_t) seen.known / ((uint64_t) seen.new_ones + LEAST_SEEN)'],
])
change('native/deflate-paths.c', [
	[' * have only 3 to 6 bytes. */', ' * have only 3 to 6 bytes. Proof: any-loads */'],
	['next + prices->literals[data[i]];\n		const unsigned count = p->counts[i];', 'next + any_at(&prices->literals[any_at(&data[i])]);\n		const unsigned count = any_at(&p->counts[i]);'],
	['const Step s = p->options[options];', 'const Step s = any_at(&p->options[options]);'],
	['next + prices->distances[s.symbol % (DISTANCES + 2)])', 'next + any_at(&prices->distances[s.symbol % (DISTANCES + 2)]))'],
	['literal + prices->literals[data[i - 1]];', 'literal + any_at(&prices->literals[any_at(&data[i - 1])]);'],
	['next = best[start];', 'next = any_at(&best[start]);'],
	['			const unsigned shorter = from[k].length;   /* by three bytes */\n			const vec distance = wasm_i32x4_splat(prices->distances[from[k].symbol % (DISTANCES + 2)] + 8 * k);', '			const Step s = any_at(&from[k]);\n			const unsigned shorter = s.length;   /* by three bytes */\n			const vec distance = wasm_i32x4_splat(any_at(&prices->distances[s.symbol % (DISTANCES + 2)]) + 8 * k);'],
	['Step s = from[k < count ? k : 0];', 'Step s = any_at(&from[k < count ? k : 0]);'],
])
