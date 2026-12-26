import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate.c', [
	['	needs(BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)))\n	writes(d->at, d->row_at, NEW_BLOCK(d)', '	needs(FROM_START(d) && BITS(&d->block.bits, PACKED / 2) && object(d->block.bits.to, sizeof(Output)))\n	writes(d->at, d->row_at, NEW_BLOCK(d)'],
	['		keeps(!good || (PLACED(d) && FITS(d) && b->count', '		keeps(d->at == BEGIN + (i < n ? i : n))\n		keeps(!good || (PLACED(d) && FITS(d) && b->count'],
])
change('native/deflate-paths.c', [
	['		keeps(count == 0 || longest->length + SHORTEST <= (int) most)\n', '		keeps(count == 0 ? best == 0 : longest->length + SHORTEST <= (int) most)\n'],
	['	size_t i = 0, all = 0;\n', '	size_t i = 0, all = 0;\n	Step found[PATH_OPTIONS], longest;\n'],
	['		writes(i, all, whole(p))\n		keeps(i <= n && all', '		writes(i, all, whole(p), whole(found), longest)\n		keeps(i <= n && all'],
	['		Step longest = { 0 };\n		Step found[PATH_OPTIONS];\n', ''],
])
