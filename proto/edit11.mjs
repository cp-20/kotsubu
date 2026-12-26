import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate-parts.c', [
	['	gives(!returned || p->sequence > before(p->sequence) || p->literal > before(p->literal))\n', '	gives(returned == 0 || (returned == 1 && (p->sequence > before(p->sequence) || p->literal > before(p->literal))))\n'],
	['/* Write what is between two places. */\nstatic int\nwrite_part(Block *b, const uint8_t *from, size_t n, const Mark *start, const Mark *end, int last)', '/* Write what is between two places. `uses` has the numbers of all of that. */\nstatic int\nwrite_part(Block *b, const uint8_t *from, size_t n, const Mark *start, const Mark *end, const Uses *uses, int last)'],
	['object(end, sizeof(Mark)) && MARKED(b, start)', 'object(end, sizeof(Mark)) && object(uses, sizeof(Uses)) && MARKED(b, start)'],
	['	b->sampled = 0;\n', '	b->uses = *uses;\n	b->sampled = 0;\n'],
	['	Uses next;\n', '	Uses here, next;\n'],
	['next_piece(b, &further, &b->uses);', 'next_piece(b, &further, &here);'],
	['float bits = bits_for(&b->uses, &none);', 'float bits = bits_for(&here, &none);'],
	['writes(more, further, end, start, next, bits,', 'writes(more, further, end, start, here, next, bits,'],
	['		keeps(BLOCK_AS(b, entered)', '		keeps(more == 0 || more == 1)\n		keeps(BLOCK_AS(b, entered)'],
	['		lessens(b->count - further.sequence + b->literal_count - further.literal)\n', '		lessens(b->count - further.sequence + b->literal_count - further.literal, more)\n'],
	['joined = bits_for(&b->uses, &next);', 'joined = bits_for(&here, &next);'],
	['add_uses(&b->uses, &next);', 'add_uses(&here, &next);'],
	['write_part(b, from, n, &start, &end, 0)', 'write_part(b, from, n, &start, &end, &here, 0)'],
	['			b->uses = next;\n', '			here = next;\n'],
	['write_part(b, from, n, &start, &end, last)', 'write_part(b, from, n, &start, &end, &here, last)'],
])
change('native/deflate.c', [
	['gives(!returned || (PLACED(d) && FLUSHED(&d->block.bits) && (last || (FITS(d) && ', 'gives(!returned || (FLUSHED(&d->block.bits) && (last || (PLACED(d) && FITS(d) && '],
	['		const Step s = p->steps[i];\n', '		const Step s = any_at(&p->steps[i]);\n'],
	['b->literals[b->literal_count++] = data[i];', 'b->literals[b->literal_count++] = any_at(&data[i]);'],
	['int\ndeflate_small(Deflater *d, size_t n)', '/* Proof: any-loads */\nint\ndeflate_small(Deflater *d, size_t n)'],
])
change('native/deflate-paths.c', [
	['		const unsigned count = all <= ALL_OPTIONS ? options_at(p, data, i, most, unit, row, p->options + all, &longest) : 0;\n', '		Step found[PATH_OPTIONS];\n		const unsigned count = all <= ALL_OPTIONS ? options_at(p, data, i, most, unit, row, found, &longest) : 0;\n'],
	['			p->counts[i++] = count;\n', '			if (count)\n				memcpy(p->options + all, found, sizeof(found));\n			p->counts[i++] = count;\n'],
])
