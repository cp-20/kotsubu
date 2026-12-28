/* Writes lossless WebP data that takes random decisions: every kind of code and
 * transform, in all orders, with symbols that no encoder would choose. */
#pragma once
#include "check.h"

static uint8_t *file;
static size_t room, bits;            /* the number of bits so far */

static void
put(uint32_t value, int count)
{
	if (bits / 8 + 8 > room)
		file = realloc(file, room = 2 * room + 64);
	uint8_t *const p = file + bits / 8;
	uint64_t next = (uint64_t) value << bits % 8;
	if (bits % 8)
		next |= *p;
	memcpy(p, &next, 8);
	bits += count;
}

/* What a stream should be like */
typedef struct {
	int plain;                   /* like green, but without a cache, and there is a table of colors */
	int green;                   /* Red, blue and alpha are always the same. */
	int groups;                  /* at most */
	int reach;                   /* the number of prefixes for distances, at most 40 */
	int calm;                    /* mostly copies, and few different colors */
	int careful;                 /* Only written places of the cache are used. */
	int opaque;                  /* No literal makes a transparent pixel. In put_picture(): the only alpha, plus 1. */
	int steady;                  /* Many rows repeat the one before, or all but one pixel. Such a picture has one group and no cache. */
} Habits;

/* ---- Codes ---- */

typedef struct {
	int count;                   /* of the symbols with a code */
	uint16_t symbol[2328], code[2328];
	uint8_t length[2328];
} Code;

/* Codes for the symbols, which are in order, if the lengths are complete */
static void
number(Code *c)
{
	int next = 0;
	for (int length = 1; length <= 15; length++, next <<= 1)
		for (int i = 0; i < c->count; i++)
			if (c->length[i] == length) {
				int code = next++, turned = 0;
				for (int k = 0; k < length; k++, code >>= 1)
					turned = turned << 1 | (code & 1);
				c->code[i] = turned;
			}
}

static void
put_symbol(const Code *c, int i)
{
	if (c->count > 1)
		put(c->code[i], c->length[i]);
}

static uint32_t
place_for(uint32_t color, int cache)
{
	return color * 0x1e35a7bdu >> (32 - cache);
}

static uint32_t
some_symbol(const Code *c)
{
	return c->symbol[some(c->count)];
}

/* Some of the first symbols of an alphabet, always one below 256. If there is a cache,
 * most of its symbols are the places of colors which the other codes can have. */
static void
choose(Code *c, int alphabet, int most, const Code *others, int cache)
{
	/* Sometimes the first symbols all have the same length. */
	int longest = 0;
	while (2 << longest <= alphabet)
		longest++;
	if (most > 1 && longest && some(8) == 0) {
		const int length = 1 + some(longest);
		c->count = 1 << length;
		for (int s = 0; s < c->count; s++) {
			c->symbol[s] = s;
			c->length[s] = length;
		}
		number(c);
		return;
	}
	const int count = 1 + some(smaller(most, alphabet));
	uint8_t used[2328] = { 0 };
	const int first = some(smaller(alphabet, 256));
	used[first] = 1;
	for (int i = 1, last = first; i < count; i++) {
		/* The places of a small cache are only a tiny part of the alphabet. */
		int s = cache && some(3) == 0 ? 280 + some(1 << cache) : some(alphabet);
		if (s < 256)
			last = s;
		if (s >= 280 && cache && some(8))
			s = 280 + place_for(some_symbol(&others[2]) << 24 | some_symbol(&others[0]) << 16 | last << 8 | some_symbol(&others[1]), cache);
		used[s] = 1;
	}
	c->count = 0;
	for (int s = 0; s < alphabet; s++)
		if (used[s])
			c->symbol[c->count++] = s;
	/* Split a leaf of the tree until there are enough. */
	uint8_t length[2328] = { 1, 1 };
	for (int n = 2; n < c->count;) {
		const int i = some(3) ? n - 1 : (int) some(n);
		if (length[i] == 15)
			continue;
		length[n++] = ++length[i];
	}
	for (int i = c->count - 1; i >= 0; i--) {
		const int k = some(i + 1);
		c->length[i] = length[k];
		length[k] = length[i];
	}
	number(c);
}

/* The order of the lengths for the code of the lengths */
static const uint8_t in_order[19] = { 17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };

/* Do the first symbols have codewords, all of them with the same length? */
static int
has_one_length(const Code *c)
{
	for (int i = 1; i < c->count; i++)
		if (c->length[i] != c->length[0])
			return 0;
	return c->count > 1 && c->symbol[c->count - 1] == c->count - 1;
}

static long flat_codes;

static void
put_code(const Code *c, int alphabet)
{
	if (has_one_length(c) && some(4)) {
		/* A code with a single length needs no bits for each of them. */
		put(15 << 1, 5);
		for (int i = 0; i < 19; i++)
			put(in_order[i] == c->length[0], 3);
		const int counted = c->count != 256 || alphabet != 256 || some(2);
		put(counted, 1);
		if (counted) {
			put(7, 3);
			put(c->count - 2, 16);
		}
		flat_codes++;
		return;
	}
	if (c->count <= 2 && c->symbol[c->count - 1] < 256 && some(4)) {
		const int wide = c->symbol[0] > 1 || some(2);
		put(1 | (c->count - 1) << 1 | wide << 2, 3);
		put(c->symbol[0], wide ? 8 : 1);
		if (c->count == 2)
			put(c->symbol[1], 8);
		return;
	}
	/* The lengths have codes with four bits, or five for the last six: these
	 * are 13 to 15, repetition, and two kinds of zeros. */
	Code lengths = { .count = 19 };
	for (int i = 0; i < 19; i++) {
		lengths.symbol[i] = i;
		lengths.length[i] = i < 13 ? 4 : 5;
	}
	number(&lengths);
	put(15 << 1, 5);
	for (int i = 0; i < 19; i++)
		put(lengths.length[in_order[i]], 3);
	/* Zeros at the end need no symbols if the number of these comes first. */
	const size_t start = bits;
	const int counted = some(3) == 0;
	put(counted, 1);
	if (counted) {
		put(7, 3);
		put(0, 16);
	}
	const int end = counted ? c->symbol[c->count - 1] + 1 : alphabet;
	int symbols = 0;
	for (int s = 0, i = 0, last = 8; s < end; symbols++) {
		const int next = i < c->count ? c->symbol[i] : alphabet;
		if (s < next) {
			const int zeros = smaller(next - s, 138);
			if (zeros >= 11) {
				put_symbol(&lengths, 18);
				put(zeros - 11, 7);
				s += zeros;
			}
			else if (zeros >= 3) {
				put_symbol(&lengths, 17);
				put(zeros - 3, 3);
				s += zeros;
			}
			else {
				put_symbol(&lengths, 0);
				s++;
			}
			continue;
		}
		int run = 0;
		while (run < 6 && i + run < c->count && c->symbol[i + run] == s + run && c->length[i + run] == last)
			run++;
		if (run >= 3) {
			put_symbol(&lengths, 16);
			put(run - 3, 2);
			s += run;
			i += run;
		}
		else {
			put_symbol(&lengths, last = c->length[i++]);
			s++;
		}
	}
	if (counted) {
		if (symbols < 2) {
			put_symbol(&lengths, 0);
			symbols++;
		}
		const size_t now = bits;
		for (int i = 0; i < 16; i++) {
			const size_t at = start + 4 + i;
			file[at / 8] |= (symbols - 2) >> i << at % 8 & 1 << at % 8;
		}
		bits = now;
	}
}

/* ---- Pictures ---- */

static int
tiles(int size, int shift)
{
	return (size + (1 << shift) - 1) >> shift;
}

/* Random extra bits for the prefix of a length or distance */
static int
extra(int prefix, uint32_t *value, int *count)
{
	*count = prefix < 4 ? 0 : (prefix - 2) >> 1;
	*value = some(1 << *count);
	return prefix < 4 ? prefix + 1 : ((2 + (prefix & 1)) << *count) + *value + 1;
}

/* The distance that a number stands for: x - 8 and y for the first ones */
static int
far_away(int w, int number)
{
	static const uint8_t near[120][2] = {
		{ 8, 1 }, { 9, 0 }, { 9, 1 }, { 7, 1 }, { 8, 2 }, { 10, 0 }, { 9, 2 }, { 7, 2 }, { 10, 1 }, { 6, 1 },
		{ 10, 2 }, { 6, 2 }, { 8, 3 }, { 11, 0 }, { 9, 3 }, { 7, 3 }, { 11, 1 }, { 5, 1 }, { 10, 3 }, { 6, 3 },
		{ 11, 2 }, { 5, 2 }, { 8, 4 }, { 12, 0 }, { 9, 4 }, { 7, 4 }, { 12, 1 }, { 4, 1 }, { 11, 3 }, { 5, 3 },
		{ 10, 4 }, { 6, 4 }, { 12, 2 }, { 4, 2 }, { 8, 5 }, { 11, 4 }, { 5, 4 }, { 12, 3 }, { 4, 3 }, { 13, 0 },
		{ 9, 5 }, { 7, 5 }, { 13, 1 }, { 3, 1 }, { 10, 5 }, { 6, 5 }, { 13, 2 }, { 3, 2 }, { 12, 4 }, { 4, 4 },
		{ 11, 5 }, { 5, 5 }, { 13, 3 }, { 3, 3 }, { 8, 6 }, { 14, 0 }, { 9, 6 }, { 7, 6 }, { 14, 1 }, { 2, 1 },
		{ 10, 6 }, { 6, 6 }, { 14, 2 }, { 2, 2 }, { 12, 5 }, { 4, 5 }, { 13, 4 }, { 3, 4 }, { 11, 6 }, { 5, 6 },
		{ 14, 3 }, { 2, 3 }, { 8, 7 }, { 15, 0 }, { 9, 7 }, { 7, 7 }, { 13, 5 }, { 3, 5 }, { 15, 1 }, { 1, 1 },
		{ 12, 6 }, { 4, 6 }, { 14, 4 }, { 2, 4 }, { 10, 7 }, { 6, 7 }, { 15, 2 }, { 1, 2 }, { 11, 7 }, { 5, 7 },
		{ 15, 3 }, { 1, 3 }, { 13, 6 }, { 3, 6 }, { 14, 5 }, { 2, 5 }, { 16, 0 }, { 12, 7 }, { 4, 7 }, { 15, 4 },
		{ 1, 4 }, { 16, 1 }, { 16, 2 }, { 14, 6 }, { 2, 6 }, { 16, 3 }, { 13, 7 }, { 3, 7 }, { 15, 5 }, { 1, 5 },
		{ 16, 4 }, { 14, 7 }, { 2, 7 }, { 15, 6 }, { 1, 6 }, { 16, 5 }, { 15, 7 }, { 1, 7 }, { 16, 6 }, { 16, 7 },
	};
	if (number > 120)
		return number - 120;
	const int distance = near[number - 1][0] - 8 + near[number - 1][1] * w;
	return distance < 1 ? 1 : distance;
}

typedef struct {
	Code code[5];
} CodeGroup;

static long copies, far_copies, most_far;

/* The number of the group for each tile */
static uint16_t *
put_groups(int w, int h, int shift, int most, int *count)
{
	const int n = tiles(w, shift) * tiles(h, shift);
	uint16_t *const index = malloc(n * sizeof(*index));
	put(shift - 2, 3);
	/* One group with all 256 symbols for red and green */
	put(0, 1);
	for (int i = 0; i < 5; i++) {
		if (i == 0 || i == 1) {
			/* All of the first 256 lengths are 8, the others 0. */
			put(12 << 1, 5);
			for (int k = 0; k < 16; k++)
				put(in_order[k] == 8 || in_order[k] == 0, 3);
			put(0, 1);
			for (int s = 0; s < (i ? 256 : 280); s++)
				put(s < 256, 1);
		}
		else
			put(1, 4);
	}
	*count = 1;
	for (int i = 0; i < n; i++) {
		index[i] = some(3) ? some(most) : i % most;
		if (index[i] >= *count)
			*count = index[i] + 1;
		const int turn[2] = { index[i] & 255, index[i] >> 8 };
		for (int k = 0; k < 2; k++)
			for (int b = 7; b >= 0; b--)
				put(turn[k] >> b & 1, 1);
	}
	return index;
}

static void
put_literal(const CodeGroup *g, uint32_t color)
{
	static const int shift[4] = { 8, 16, 0, 24 };
	for (int k = 0; k < 4; k++) {
		int i = 0;
		while (g->code[k].symbol[i] != (color >> shift[k] & 255))
			i++;
		put_symbol(&g->code[k], i);
	}
}

/* A picture with random symbols. The main one can have several groups. */
static void
put_picture(int w, int h, int main, const Habits *a)
{
	/* Small ones are full soon, but until then many streams look at empty places. */
	const int steady = main && a->steady, cache = !steady && !a->plain && some(a->green ? 2 : 3) == 0 ? 1 + some(some(2) ? 3 : 11) : 0;
	put(!!cache, 1);
	if (cache)
		put(cache, 4);
	int groups = 1, shift = 0;
	uint16_t *index = NULL;
	if (main) {
		const int several = a->groups > 1 && !steady;
		put(several, 1);
		if (several)
			index = put_groups(w, h, shift = 2 + some(5), a->groups, &groups);
	}
	CodeGroup *const g = malloc(groups * sizeof(*g));
	const int alphabet[5] = { 280 + (cache ? 1 << cache : 0), 256, 256, 256, a->reach };
	const int most = 1 + some(a->calm ? 6 : some(4) ? 12 : 400);
	/* Codes with a single symbol are important, most of all for alpha. */
	const int single = some(4) ? 0 : some(16);
	for (int i = 0; i < groups; i++) {
		for (int k = 4; k >= 0; k--) {
			const int constant = k < 4 && (a->plain || a->green ? k > 0 : single >> k & 1);
			choose(&g[i].code[k], alphabet[k], constant ? 1 : most, &g[i].code[1], k ? 0 : cache);
			if (k == 3 && a->opaque)
				g[i].code[k] = (Code) { .count = 1, .symbol = { a->opaque - 1 }, .length = { 1 } };
			/* Often all groups agree. */
			if (constant && i && k && (a->calm || a->green))
				g[i].code[k] = g[0].code[k];
		}
		if (steady) {
			/* Three literals and a length from 257 on, and the distances of a row and of a pixel */
			const int last = 280 - 1 - some(8), one = some(200);
			g[i].code[0] = (Code) { .count = 4, .symbol = { one, one + 1 + some(20), one + 21 + some(30), last }, .length = { 2, 2, 2, 2 } };
			g[i].code[4] = (Code) { .count = 2, .symbol = { 0, 1 }, .length = { 1, 1 } };
			number(&g[i].code[0]);
			number(&g[i].code[4]);
		}
		for (int k = 0; k < 5; k++)
			put_code(&g[i].code[k], k == 4 ? 40 : alphabet[k]);
	}
	const int n = w * h, across = tiles(w, shift);
	uint32_t *const pixels = malloc(n * sizeof(*pixels)), colors[2048] = { 0 };
	uint8_t written[2048] = { 0 };
	for (int pos = 0; pos < n;) {
		if (steady && pos >= w && pos % w == 0 && some(3)) {
			/* Every color was a literal of this group at first. */
			const int end = pos + smaller(w * (1 + some(24)), n - pos), other = some(3) ? n : pos + some(end - pos);
			for (; pos < end; pos++) {
				pixels[pos] = pixels[pos == other ? some(pos) : pos - w];
				put_literal(g, pixels[pos]);
			}
			continue;
		}
		if (steady && pos && some(20) == 0) {
			/* Copies of the row above or of a single pixel, one behind the other */
			const int far = some(3) == 0, distance = far ? 1 : w;
			for (int left = 1 + some(4 + 6 * w / 1024); left > 0; left--) {
				uint32_t value;
				int count;
				const int length = extra(g->code[0].symbol[3] - 256, &value, &count);
				if (length > n - pos || distance > pos)
					break;
				put_symbol(&g->code[0], 3);
				put(value, count);
				put_symbol(&g->code[4], far);
				for (const int end = pos + length; pos < end; pos++)
					pixels[pos] = pixels[pos - distance];
				copies++;
			}
			if (pos == n)
				break;
		}
		const CodeGroup *const t = &g[index ? index[(pos / w >> shift) * across + (pos % w >> shift)] : 0];
		const Code *const green = &t->code[0], *const far = &t->code[4];
		int i = some(green->count), length = 0;
		for (int k = 0; a->calm && k < 4 && green->symbol[i] < 256; k++)
			i = some(green->count);
		if (green->symbol[i] >= 256 && green->symbol[i] < 280) {
			uint32_t value, further;
			int count, more;
			length = extra(green->symbol[i] - 256, &value, &count);
			const int d = some(far->count);
			const int distance = far_away(w, extra(far->symbol[d], &further, &more));
			if (length <= n - pos && distance <= pos) {
				put_symbol(green, i);
				put(value, count);
				put_symbol(far, d);
				put(further, more);
				for (int k = pos + length; pos < k; pos++) {
					const uint32_t color = pixels[pos] = pixels[pos - distance];
					if (cache) {
						colors[place_for(color, cache)] = color;
						written[place_for(color, cache)] = 1;
					}
				}
				copies++;
				far_copies += distance > most_far / 2;
				most_far = distance > most_far ? distance : most_far;
				continue;
			}
			/* There is always a color. */
			i = 0;
		}
		if (green->symbol[i] >= 280 && a->careful && !written[green->symbol[i] - 280])
			i = 0;
		put_symbol(green, i);
		uint32_t color;
		if (green->symbol[i] < 256) {
			color = green->symbol[i] << 8;
			for (int k = 1; k < 4; k++) {
				const int part = some(t->code[k].count);
				put_symbol(&t->code[k], part);
				color |= (uint32_t) t->code[k].symbol[part] << (k == 1 ? 16 : k == 2 ? 0 : 24);
			}
		}
		else
			color = colors[green->symbol[i] - 280];
		if (cache) {
			colors[place_for(color, cache)] = color;
			written[place_for(color, cache)] = 1;
		}
		pixels[pos++] = color;
	}
	free(pixels);
	free(g);
	free(index);
}

/* All that follows the size of the picture */
static void
put_stream(int w, int h, const Habits *a)
{
	int left = 15;
	const Habits usual = { .groups = 1, .reach = 40 };
	Habits own = *a;
	if (a->opaque)
		own.opaque = 256;
	for (int transforms = a->plain ? 1 : some(5); transforms--;) {
		const int kind = a->plain ? 3 : some(4);
		if (!(left >> kind & 1))
			continue;
		left ^= 1 << kind;
		put(1 | kind << 1, 3);
		if (kind < 2) {
			const int shift = 2 + some(8);
			put(shift - 2, 3);
			put_picture(tiles(w, shift), tiles(h, shift), 0, &usual);
			if (a->opaque && kind == 0)
				own.opaque = 1;
		}
		else if (kind == 3) {
			/* All numbers but the first one are behind the end of a table with one color. */
			const int single = a->opaque && some(2), colors = single ? 1 : 1 + some(some(2) ? 256 : 17);
			put(colors - 1, 8);
			put_picture(colors, 1, 0, single ? &(Habits) { .groups = 1, .reach = 40, .opaque = 256 } : &usual);
			w = tiles(w, colors > 16 ? 0 : colors > 4 ? 1 : colors > 2 ? 2 : 3);
		}
	}
	put(0, 1);
	put_picture(w, h, 1, &own);
	bits = (bits + 7) / 8 * 8;
}
