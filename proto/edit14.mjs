import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate.c', [['		keeps(d->at == BEGIN + (i < n ? i : n))\n', '		keeps(d->at == BEGIN + (i < n ? i : n) && d->filled == d->at)\n']])
change('native/deflate-paths.c', [
	['static void\ncount_steps(', '/* Proof: any-loads */\nstatic void\ncount_steps('],
	['		const Step s = p->steps[i];\n		if (s.distance) {\n			u->lengths', '		const Step s = any_at(&p->steps[i]);\n		if (s.distance) {\n			u->lengths'],
	['u->literals[data[i]]++;', 'u->literals[any_at(&data[i])]++;'],
])
