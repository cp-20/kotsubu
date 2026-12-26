import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/png-writer.c', 'utf8')
for (const [from, to] of [
	['	BANDS = 4, BAND = 8,           /* parts', '	BANDS = 8, BAND = 8,           /* parts'],
	['unwind try_bands.0:5 */', 'unwind try_bands.0:9 */'],
	['rate < 942 ? NO_FILTER : rate < 1045 ? try_bands(w) : IN_GROUPS;', 'rate < 800 ? NO_FILTER : rate < 1100 ? try_bands(w) : IN_GROUPS;'],
]) { if (text.split(from).length !== 2) throw new Error(from); text = text.replace(from, () => to) }
writeFileSync('native/png-writer.c', text)
