import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync } from 'node:fs'
const old = execFileSync('git', ['show', 'HEAD:native/png-writer.c'], { encoding: 'utf8' })
const trial = old.slice(old.indexOf('/* The same for some rows */'), old.indexOf('/* Choose the filters for a picture without a palette'))
let text = readFileSync('native/png-writer.c', 'utf8')
for (const [from, to] of [
	['/* Choose the filters for a picture without a palette', trial + '/* Choose the filters for a picture without a palette'],
	['	else\n		w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;\n', '	else if (narrow)\n		w->way = IN_GROUPS;\n	else\n		w->way = rate < LOW ? NO_FILTER : rate < HIGH ? try_bands(w) : IN_GROUPS;\n'],
	['	LEAST_SEEN = 50,               /* A few pixels don\'t tell much. */\n', '	LEAST_SEEN = 50,               /* A few pixels don\'t tell much. */\n	BANDS = 4, BAND = 8,           /* parts of the picture for a trial, and their rows */\n'],
	['enum {\n	TINY = 1 << 12,', '#ifndef LOW\n#define LOW 942\n#define HIGH 1045\n#endif\nenum {\n	TINY = 1 << 12,'],
]) { if (text.split(from).length !== 2) throw new Error(from); text = text.replace(from, () => to) }
writeFileSync('native/png-writer.c', text)
