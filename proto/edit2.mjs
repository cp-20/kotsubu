import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/deflate.c', 'utf8')
for (const [from, to] of [
[`look_at(const Deflater *d, Tables *t, size_t at, size_t end, unsigned up, const int unit)
{`, `look_at(const Deflater *d, Tables *t, size_t at, size_t end, unsigned up, const int unit)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && object(t, sizeof(Tables)))
	needs(d->oldest >= VECTOR && d->oldest <= BEGIN && at >= BEGIN && at < end && end <= WINDOW)
	needs(up >= 1 && up <= HISTORY && unit >= 1 && unit <= 4)
	writes(whole(t))
	gives(MATCH_AT(returned, at))
)
{`],
[`enum { ALONG = 1 << 20 };
`, `#define MATCH_AT(m, at) ((m).distance >= 1 && (m).distance <= HISTORY && (m).distance <= (at) - VECTOR)
`],
[`/* The best match at one place. A gain of ALONG means that it goes on for a whole vector with
 * the pixel before or above, and nobody looked any further. Proof: any-loads */
`, `/* This gain means that a match goes on for a whole vector with the pixel before or above, and
 * nobody looked any further. */
enum { ALONG = 1 << 20 };

/* The best match at one place. Proof: any-loads */
`],
['best.gain > 0 && MATCH_RIGHT(best, at, up, unit))', 'best.gain > 0 && MATCH_AT(best, at))'],
]) {
	if (text.split(from).length !== 2) throw new Error(from)
	text = text.replace(from, () => to)
}
writeFileSync('native/deflate.c', text)
