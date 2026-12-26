import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/png-writer.c', 'utf8')
for (const [from, to] of [
	['	BANDS = 8, BAND = 8,           /* parts of the picture for a trial, and their rows */\n', '	BANDS = 8, BAND = 8,           /* parts of the picture for a trial, and their rows */\n	TALL = 256,                    /* rows: A trial takes little of the time. */\n'],
	['	needs(TARGET(w) && w->kind != PALETTE)\n	writes(*w->out, heap, ALL_OF(w->deflater))\n	gives(returned == NO_FILTER', '	needs(TARGET(w) && w->kind != PALETTE && w->from.h >= TALL)\n	writes(*w->out, heap, ALL_OF(w->deflater))\n	gives(returned == NO_FILTER'],
	['	const int height = w->from.h, bands = height < (BANDS + 1) * BAND ? 1 : BANDS, rows = bands == 1 ? height : BAND;\n', ''],
	['	for (int i = 0; i < bands; i++) {\n		const int first = (2 * i + 1) * (height - rows) / (2 * bands);\n		none += size_of_band(w, first, rows, NO_FILTER);\n		some += size_of_band(w, first, rows, IN_GROUPS);\n', '	for (int i = 0; i < BANDS; i++) {\n		const int first = (2 * i + 1) * (w->from.h - BAND) / (2 * BANDS);\n		none += size_of_band(w, first, BAND, NO_FILTER);\n		some += size_of_band(w, first, BAND, IN_GROUPS);\n'],
	['	else if (narrow)\n		w->way = IN_GROUPS;\n	else\n		w->way = rate < 800 ? NO_FILTER : rate < 1100 ? try_bands(w) : IN_GROUPS;\n', '	else if (narrow || w->from.h < TALL)\n		w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;\n	else\n		w->way = rate < 800 ? NO_FILTER : rate < 1100 ? try_bands(w) : IN_GROUPS;\n'],
]) { if (text.split(from).length !== 2) throw new Error(from); text = text.replace(from, () => to) }
writeFileSync('native/png-writer.c', text)
