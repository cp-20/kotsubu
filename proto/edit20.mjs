import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate.h', [
	['	int patient;                   /* see deflate_patiently() */\n', '	int patient;                   /* see deflate_patiently() */\n	int found_some;                /* At least a quarter of the last rows was a copy. */\n'],
	['(d)->patient, (d)->repeated', '(d)->patient, (d)->found_some, (d)->repeated'],
	['(d)->kind, (d)->copied, (d)->adler', '(d)->kind, (d)->copied, (d)->found_some, (d)->adler'],
])
change('native/deflate.c', [
	['	const int anywhere = ANYWHERE(unit) && d->patient;\n', '	/* In noise, there is nothing to find anywhere. */\n	const int anywhere = ANYWHERE(unit) && d->patient && d->found_some;\n'],
	['	d->copied = 1;\n	d->repeated = 0;\n', '	d->copied = d->found_some = 1;\n	d->repeated = 0;\n'],
	['	d->up = d->row;\n	count_uses(&d->block);\n', '	d->found_some = 4 * (n - new_ones) > n;\n	d->up = d->row;\n	count_uses(&d->block);\n'],
])
