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
	['#ifdef ONEFLAG\n	if (w->patient && (w->way != IN_GROUPS || w->kind == PALETTE))\n		deflate_patiently(d, 1);\n#else\n	if (w->patient)\n		deflate_patiently(d, w->way != IN_GROUPS || w->kind == PALETTE);\n#endif\n', '	if (w->patient && (w->way != IN_GROUPS || w->kind == PALETTE))\n		deflate_patiently(d);\n'],
	['	deflate_patiently(d, 1);\n', '	deflate_patiently(d);\n'],
	['	const int height = w->from.h, part = height / (8 * BANDS), most = part < BAND ? BAND : part < BAND_MOST ? part : BAND_MOST;\n	const int bands = height < (BANDS + 1) * BAND ? 1 : BANDS, rows = bands == 1 ? height : most;\n', '	const int height = w->from.h, bands = height < (BANDS + 1) * BAND ? 1 : BANDS, rows = bands == 1 ? height : BAND;\n'],
	['#ifndef BAND_MOST\n#define BAND_MOST 9999\n#endif\n#ifndef LOW\n#define LOW 942\n#define HIGH 1045\n#endif\n', ''],
	['#ifdef MARGIN\n	none += none / MARGIN;\n#endif\n', ''],
	['rate < LOW ? NO_FILTER : rate < HIGH ? try_bands(w)', 'rate < 942 ? NO_FILTER : rate < 1045 ? try_bands(w)'],
	['#ifndef NO_PARSER\n', ''], ['		return compress_well(w, crc);\n#endif\n', '		return compress_well(w, crc);\n'],
])
change('native/deflate.h', [
	['	int patient;                   /* Look a bit further for matches, */\n	int splits;                    /* and end blocks where that makes them shorter. */\n', '	int patient;                   /* see deflate_patiently() */\n'],
	['(d)->patient, (d)->splits, (d)->repeated', '(d)->patient, (d)->repeated'],
	['/* Right after the start: search longer for matches, and maybe also end blocks where that\n * makes them shorter. This does little for photos after a filter. */\nvoid deflate_patiently(Deflater *d, int splits)\nPROMISE(needs(object(d, sizeof(Deflater))) writes(d->patient, d->splits));', '/* Right after the start: look a bit further for matches, and end blocks where that makes the\n * data shorter. This does little for photos after a filter. */\nvoid deflate_patiently(Deflater *d)\nPROMISE(needs(object(d, sizeof(Deflater))) writes(d->patient));'],
	['d->row_at, d->splits, d->adler', 'd->row_at, d->patient, d->adler'],
])
change('native/deflate.c', [
	['#ifdef PLAINONLY\n#define PLAIN_ONLY && d->kind == PLAIN\n#else\n#define PLAIN_ONLY\n#endif\n', ''],
	['ANYWHERE(unit) && d->patient PLAIN_ONLY;', 'ANYWHERE(unit) && d->patient;'],
	['	d->patient = d->splits = 0;\n', '	d->patient = 0;\n'],
	['(d->splits ? write_parts', '(d->patient ? write_parts'],
	['deflate_patiently(Deflater *d, int splits)\n{\n	d->patient = 1;\n	d->splits = splits;\n}', 'deflate_patiently(Deflater *d)\n{\n	d->patient = 1;\n}'],
	['	d->splits = 1;\n', '	d->patient = 1;\n'],
])
