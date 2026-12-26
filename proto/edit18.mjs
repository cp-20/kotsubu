import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/png-writer.c', [
	['	if (w->patient)\n		deflate_patiently(d, w->way != IN_GROUPS || w->kind == PALETTE);\n', '#ifdef ONEFLAG\n	if (w->patient && (w->way != IN_GROUPS || w->kind == PALETTE))\n		deflate_patiently(d, 1);\n#else\n	if (w->patient)\n		deflate_patiently(d, w->way != IN_GROUPS || w->kind == PALETTE);\n#endif\n'],
	['most = height / (8 * BANDS) > BAND ? height / (8 * BANDS) : BAND;', 'part = height / (8 * BANDS), most = part < BAND ? BAND : part < BAND_MOST ? part : BAND_MOST;'],
	['#ifndef LOW\n', '#ifndef BAND_MOST\n#define BAND_MOST 9999\n#endif\n#ifndef LOW\n'],
])
