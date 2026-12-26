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
	['	int splits;                    /* Blocks end where that makes them shorter. */\n', '	int careful;                   /* Look a bit further for matches, */\n	int splits;                    /* and end blocks where that makes them shorter. */\n'],
	['(d)->copied, (d)->splits, (d)->repeated', '(d)->copied, (d)->careful, (d)->splits, (d)->repeated'],
	[`/* Right after the start: end blocks where that makes the data shorter. This takes some
 * time, and does little for photos after a filter. */
void deflate_split(Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->splits));
`, `/* Right after the start: search longer for matches, and maybe also end blocks where that
 * makes them shorter. This does little for photos after a filter. */
void deflate_carefully(Deflater *d, int splits)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->careful, d->splits));
`],
])
let text = readFileSync('native/deflate.c', 'utf8')
text = text.replace('void\ndeflate_split(Deflater *d)\n{\n	d->splits = 1;\n}', 'void\ndeflate_carefully(Deflater *d, int splits)\n{\n	d->careful = 1;\n	d->splits = splits;\n}')
const start = text.indexOf('search(Deflater *d, size_t end, unsigned up, const int unit)'), end = text.indexOf('/* What a search needs, and what it does.')
let body = text.slice(start, end).replaceAll('ANYWHERE(unit)', 'anywhere').replace('	const Search all = search_in(d);\n', '	const int anywhere = ANYWHERE(unit) && d->careful;\n	const Search all = search_in(d);\n')
text = text.slice(0, start) + body + text.slice(end)
writeFileSync('native/deflate.c', text)
change('native/png-writer.c', [
	['	if (w->way != IN_GROUPS || w->kind == PALETTE)\n		deflate_split(d);\n', '#ifndef FRAMES_CAREFUL\n	if (w->patient)\n#endif\n#ifdef FRAMES_WHOLE\n		deflate_carefully(d, w->patient && (w->way != IN_GROUPS || w->kind == PALETTE));\n#else\n		deflate_carefully(d, w->way != IN_GROUPS || w->kind == PALETTE);\n#endif\n'],
	['	if (!small)\n		choose_way(w);\n', '	w->way = IN_GROUPS;\n#ifdef FRAMES_WAY\n	if (!small)\n		choose_way(w);\n#endif\n'],
	['	deflate_start(d, DEFLATE_ROOM, 1, c.crc, w->out);\n', '	deflate_start(d, DEFLATE_ROOM, 1, c.crc, w->out);\n	deflate_carefully(d, 1);\n'],
	['	if (w->patient && !limit &&', '#ifndef NO_PARSER\n	if (w->patient && !limit &&'],
	['		return compress_well(w, crc);\n', '		return compress_well(w, crc);\n#endif\n'],
	['	else\n		w->way = rate < 942 ? NO_FILTER : rate < 1045 ? try_bands(w) : IN_GROUPS;', '	else\n#ifdef NO_TRIAL\n		w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;\n#else\n		w->way = rate < 942 ? NO_FILTER : rate < 1045 ? try_bands(w) : IN_GROUPS;\n#endif'],
])
