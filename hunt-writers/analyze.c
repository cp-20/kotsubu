/* Measure which coding choices explain the size of a lossless result. */
#include "../native/vp8l-any.c"
#include <assert.h>
static unsigned stats[32];

unsigned *analyze(const uint32_t *data, int w, int h)
{
	memset(stats, 0, sizeof(stats));
	size_t n = (size_t)w*h;
	Photo s;
	Vp8l *v = vp8l_new();
	Buffer b = { 0 };
	assert(v && photo_new(&s, data, n, w, w, h));
	Choice c = choose_way(&s);
	stats[0] = photo_bits(&s);
	Look l = look_at(data, n, w, w, h);
	stats[1] = l.all ? (9 * l.fresh + 9 * (l.fresh - l.known)) * 1024 / l.all : 0;
	stats[2] = c.is_photo;
	stats[3] = c.is_clear;
	if (!write_drawing(v, data, n, w, w, h, n, c.cache_bits, &b)) stats[4] = b.size;
	b.size = 0;
	if (!write_photo(v, &s, n, &b)) stats[5] = b.size;
	b.size = 0;
	for (int i = 0; i < s.all; ++i) {
		const Tile t = s.tiles[i];
		stats[6] += s.calm && t.group == 0;
		stats[7]++;
		stats[8 + t.mode]++;
		stats[14] += t.energy == 0;
		stats[15] += t.energy < 5;
		stats[16] += t.energy < 16;
		stats[17] += t.energy < 48;
	}
	for (int i = 0; i < s.all; ++i) s.tiles[i].group = 0;
	s.calm = 1;
	s.count = 1;
	if (!write_photo_as(v, &s, s.opaque == 1, n, &b)) stats[18] = b.size;
	b.size = 0;
	for (int i = 0; i < s.all; ++i) s.tiles[i].mode = 4;
	if (!write_photo_as(v, &s, s.opaque == 1, n, &b)) stats[19] = b.size;
	free(b.data);
	free(s.tiles);
	vp8l_free(v);
	return stats;
}
