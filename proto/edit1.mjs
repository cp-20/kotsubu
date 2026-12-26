import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 60)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
const png = readFileSync('native/png-writer.c', 'utf8')
const start = png.indexOf('/* Try both ways with some bands of the picture. */'), end = png.indexOf('/* Choose the filters for a picture without a palette')
change('native/png-writer.c', [[png.slice(start, end), `/* The same for some rows */
static size_t
size_of_band(const Writer *w, int first, int rows, enum Ways way)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE && first >= 0 && rows >= 1 && rows <= w->from.h && first <= w->from.h - rows)
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(SAME_BUFFERS(w->deflater))
)
{
	Writer band = *w;
	inside(first, rows - 1, w->from.h - 1, w->stride);
	band.from.pixels += row_offset(first, w->from.h, w->stride);
	band.from.h = rows;
	return size_of(&band, way);
}

/* Try both ways with some bands of the picture. */
static enum Ways
try_bands(const Writer *w)
PROMISE(
	needs(object(w, sizeof(Writer)) && SOURCE(w) && MEASURED(w) && COLORS_OF(w))
	needs(TARGET(w) && w->kind != PALETTE)
	writes(*w->out, heap, ALL_OF(w->deflater))
	gives(returned == NO_FILTER || returned == IN_GROUPS)
	gives(SAME_BUFFERS(w->deflater))
)
{
	const int height = w->from.h, most = height / (8 * BANDS) > BAND ? height / (8 * BANDS) : BAND;
	const int bands = height < (BANDS + 1) * BAND ? 1 : BANDS, rows = bands == 1 ? height : most;
	size_t none = 0, some = 0;
	for (int i = 0; i < bands; i++)
	LOOP(
		writes(i, none, some, *w->out, heap, ALL_OF(w->deflater))
		keeps(i >= 0 && i <= bands && BUFFERS_STAY(w->deflater))
		lessens(bands - i)
	) {
		const int first = (2 * i + 1) * (height - rows) / (2 * bands);
		none += size_of_band(w, first, rows, NO_FILTER);
		some += size_of_band(w, first, rows, IN_GROUPS);
	}
	return none < some ? NO_FILTER : IN_GROUPS;
}

`]])
change('native/deflate.c', [[`			for (int i = FURTHER; i && best.gain < ALONG && best.length < LONG_ENOUGH && at + 1 < end; i--) {`,
`			for (int i = FURTHER; i && best.gain < ALONG && best.length < LONG_ENOUGH && at + 1 < end; i--)
			LOOP(
				writes(i, at, best, whole(d->tables))
				keeps(i >= 0 && i <= FURTHER && at >= entered(at) && at < end && best.gain > 0 && MATCH_RIGHT(best, at, up, unit))
				lessens(i)
			) {`]])
