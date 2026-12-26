import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
const png = readFileSync('native/png-writer.c', 'utf8')
const trial = png.slice(png.indexOf('/* The same for some rows */'), png.indexOf('/* Choose the filters for a picture without a palette'))
change('native/png-writer.c', [
	[trial, ''],
	['	else if (narrow)\n		w->way = IN_GROUPS;\n	else\n#ifdef NO_TRIAL\n		w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;\n#else\n		w->way = rate < 942 ? NO_FILTER : rate < 1045 ? try_bands(w) : IN_GROUPS;\n#endif', '	else\n		w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;'],
	['	BANDS = 4, BAND = 8,          /* parts of the picture for a trial, and their rows */\n', ''],
	['#ifndef FRAMES_CAREFUL\n	if (w->patient)\n#endif\n#ifdef FRAMES_WHOLE\n		deflate_patiently(d, w->patient && (w->way != IN_GROUPS || w->kind == PALETTE));\n#else\n		deflate_patiently(d, w->way != IN_GROUPS || w->kind == PALETTE);\n#endif\n', '	if (w->patient)\n		deflate_patiently(d, w->way != IN_GROUPS || w->kind == PALETTE);\n'],
	['	/* write_data() tries both ways for small ones. */\n	const int small = r.w * r.h <= SMALL;\n	w->way = IN_GROUPS;\n#ifdef FRAMES_WAY\n	if (!small)\n		choose_way(w);\n#endif\n', '	w->way = IN_GROUPS;\n'],
	['return write_data(w, c, small) &&', 'return write_data(w, c, r.w * r.h <= SMALL) &&'],
])
change('native/deflate.h', [
	['	int splits;                    /* and end blocks', '	int worth;                     /* if the last rows had some, */\n	int splits;                    /* and end blocks'],
	['(d)->patient, (d)->splits, (d)->repeated', '(d)->patient, (d)->worth, (d)->splits, (d)->repeated'],
	['(d)->kind, (d)->copied, (d)->adler', '(d)->kind, (d)->copied, (d)->worth, (d)->adler'],
])
change('native/deflate.c', [
	['ANYWHERE(unit) && d->patient;', 'ANYWHERE(unit) && d->patient && d->worth;'],
	['	d->copied = 1;\n	d->repeated = 0;\n', '	d->copied = d->worth = 1;\n	d->repeated = 0;\n'],
	['	d->up = d->row;\n	count_uses(&d->block);\n', '#ifdef WORTH\n	d->worth = WORTH * (n - new_ones) > n;\n#endif\n	d->up = d->row;\n	count_uses(&d->block);\n'],
])
