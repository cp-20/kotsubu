/* Frames of random pixels on a canvas, against a plain model that draws and marks one pixel after another, and frames that disappear. */
#include "../drawn.h"
#include "check.h"

enum { MOST = 600, WORDS = MARK_WORDS(MOST) + 1 };

/* Usually only opaque pixels, holes, and some that are there already. Holes can have a hidden color. */
static uint32_t
next_pixel(int kind, uint32_t below)
{
	const uint32_t color = some(1 << 24);
	switch (some(kind == 3 ? 5 : 4)) {
	case 0: return kind == 1 ? 0 : 0xff000000 | color;
	case 1: return 0;
	case 2: return kind ? below : color;
	case 3: return kind == 2 ? 0 : 0xff000000 | color;
	default: return some(256) << 24 | color;
	}
}

static void
check_row(int w, int column, int blend, int kind)
{
	uint32_t in[MOST], out[MOST + 1], want[MOST + 1];
	uint16_t marks[WORDS], wanted[WORDS];
	const int turned = some(2);
	int faint = 0;
	/* A canvas has no hidden colors. */
	for (int x = 0; x <= w; x++)
		out[x] = want[x] = some(3) ? 0xff000000 | some(1 << 24) : kind == 3 && some(2) ? (1 + some(255)) << 24 | some(1 << 24) : 0;
	const int same = some(3);
	for (int x = 0; x < w; x++)
		in[x] = same == 1 ? out[x] : same == 2 && x < w / 2 ? 0 : next_pixel(kind, out[x]);
	/* There can be marks from another row of the same line. */
	for (int i = 0; i < WORDS; i++)
		marks[i] = wanted[i] = some(4) ? 0 : some(1 << 16);
	for (int x = 0; x < w; x++) {
		uint32_t now = blend ? over(in[x], want[x]) : in[x];
		if (now >> 24 == 0)
			now = 0;
		if (now != want[x]) {
			wanted[(column + x) / 16] |= 1 << (column + x) % 16;
			faint |= now >> 24 != 0 && now >> 24 != 255;
		}
		want[x] = now;
	}
	/* Red and blue can have the places of each other in the frame. */
	for (int x = 0; x < w && turned; x++)
		in[x] = (in[x] & 0xff00ff00) | (in[x] >> 16 & 255) | (in[x] & 255) << 16;
	const int found = draw_changes(turned, out, in, w, blend, marks, column);
	if (memcmp(out, want, 4 * (w + 1)))
		fail("%d pixels from column %d, blend %d, kind %d: wrong pixels", w, column, blend, kind);
	if (memcmp(marks, wanted, sizeof(marks)))
		fail("%d pixels from column %d, blend %d, kind %d: wrong marks", w, column, blend, kind);
	/* It can also count pixels that stay as they were. */
	if (faint > found || (found && kind != 3))
		fail("%d pixels from column %d, blend %d, kind %d: faint %d instead of %d", w, column, blend, kind, found, faint);
}

static void
check_clear(int w, int column)
{
	uint32_t out[MOST + 1], want[MOST + 1] = { 0 };
	uint16_t marks[WORDS], wanted[WORDS];
	for (int i = 0; i < WORDS; i++)
		marks[i] = wanted[i] = some(4) ? 0 : some(1 << 16);
	for (int x = 0; x <= w; x++) {
		out[x] = some(3) ? (1 + some(255)) << 24 | some(1 << 24) : 0;
		if (x < w && out[x])
			wanted[(column + x) / 16] |= 1 << (column + x) % 16;
	}
	want[w] = out[w];
	clear_marked(out, w, marks, column);
	if (memcmp(out, want, 4 * (w + 1)) || memcmp(marks, wanted, sizeof(marks)))
		fail("%d pixels from column %d don't disappear in the right way", w, column);
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 20000);
	for (int i = 0; i < n; i++) {
		const int w = 1 + some(MOST - 1), column = some(MOST - w);
		check_row(w, column, some(2), some(4));
		check_clear(w, column);
	}
	printf("drawn: %d rows\n", n);
	return finish();
}
