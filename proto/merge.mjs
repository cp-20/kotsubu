import { readFileSync, writeFileSync } from 'node:fs'
// Resolve each conflict with a function of both sides
const resolve = (file, ways) => {
	let i = 0
	const text = readFileSync(file, 'utf8').replace(/<<<<<<< [^\n]*\n([\s\S]*?)=======\n([\s\S]*?)>>>>>>> [^\n]*\n/g, (_, ours, theirs) => ways[i++](ours, theirs))
	if (i !== ways.length) throw new Error(`${file}: ${i} conflicts`)
	writeFileSync(file, text)
}
const swap = (text, from, to) => { if (text.split(from).length !== 2) throw new Error(from); return text.replace(from, () => to) }
resolve('native/deflate-blocks.c', [ours => swap(swap(ours, '	if (b->literal_count > 4 * PAIRS)\n', '	const size_t literals = b->literal_count - b->first_literal;\n	if (literals > 4 * PAIRS)\n'), 'many = b->literal_count > 4', 'many = literals > 4')])
let text = readFileSync('native/deflate-blocks.c', 'utf8')
text = swap(text, `	if (b->count < LITERALS)
		for (size_t i = 0; i < b->count; i++)`, `	if (b->count - b->first < LITERALS)
		for (size_t i = b->first; i < b->count; i++)`)
writeFileSync('native/deflate-blocks.c', text)
resolve('native/deflate.h', [(ours, theirs) => theirs.slice(0, theirs.indexOf('/* Right after the start: only find out')) + ours])
resolve('native/png-writer.c', [
	(ours, theirs) => theirs.slice(0, theirs.lastIndexOf('/* Compress all rows')) + ours,
	() => `	if (limit)
		deflate_measure(d, limit);
	else if (w->patient && (w->way == NO_FILTER || w->kind == PALETTE) && line * height <= SMALL_ROOM)
		return compress_well(w);
	if (w->way != IN_GROUPS || w->kind == PALETTE)
		deflate_split(d);
`])
resolve('native/test/png-models.c', [(ours, theirs) => ours + '}\n\n' + theirs, (ours, theirs) => ours + theirs])
