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
	['	int worth;                     /* if the last rows had some, */\n', ''],
	['(d)->patient, (d)->worth, (d)->splits', '(d)->patient, (d)->splits'],
	['(d)->copied, (d)->worth, (d)->adler', '(d)->copied, (d)->adler'],
])
change('native/deflate.c', [
	['ANYWHERE(unit) && d->patient && d->worth;', 'ANYWHERE(unit) && d->patient PLAIN_ONLY;'],
	['#define ANYWHERE(unit) ((unit) != 3)\n', '#define ANYWHERE(unit) ((unit) != 3)\n#ifdef PLAINONLY\n#define PLAIN_ONLY && d->kind == PLAIN\n#else\n#define PLAIN_ONLY\n#endif\n'],
	['	d->copied = d->worth = 1;\n', '	d->copied = 1;\n'],
	['#ifdef WORTH\n	d->worth = WORTH * (n - new_ones) > n;\n#endif\n', ''],
])
change('native/png-writer.c', [['	return none < some ? NO_FILTER', '#ifdef MARGIN\n	none += none / MARGIN;\n#endif\n	return none < some ? NO_FILTER']])
