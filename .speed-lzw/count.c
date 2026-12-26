/* What the LZW codes of these GIF files are like. A plain reader, with a model of the first cache and of the branches. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static uint8_t file[1 << 26], *out; static uint32_t place[4100], size[4100]; static uint32_t made[4100];
typedef struct { double frames, codes, pixels, clears, full, lit, d[6], s[8], failed, near, miss[4], wrong[4], broken, longs, special, inside; } Count;
static Count c; enum { SETS = 64, WAYS = 8 };
static uint64_t line[SETS][WAYS]; static uint32_t used[SETS][WAYS], now;
static int touch(uint64_t at) { uint64_t l = at >> 6; int s = l % SETS, w = 0; now++;
	for (int i = 0; i < WAYS; i++) if (line[s][i] == l + 1) { used[s][i] = now; return 0; } else if (used[s][i] < used[s][w]) w = i;
	line[s][w] = l + 1; used[s][w] = now; return 1; }
static int span(uint64_t at, int n) { int m = touch(at); if ((at + n - 1) >> 6 != at >> 6) m += touch(at + n - 1); return m; }
static int8_t guess[4][1 << 14]; static uint32_t past;
static int wrong(int k, int is) { int8_t *g = &guess[k][(past ^ k * 77) & 16383]; int bad = (*g >= 0) != is; if (is && *g < 1) ++*g; if (!is && *g > -2) --*g; past = past << 1 | is; return bad; }
/* The last stores of pixels, with the number of the code */
static void frame(const uint8_t *p, int bits, uint32_t count, int full_size) {
	(void) full_size; uint32_t n = (1u << bits) + 1, clear = 1u << bits, w = bits + 1, to = 0, acc = 0, have = 0, left = *p++, codes = 0; int last = -1;
	uint32_t starts[4096]; c.frames++;
	while (to < count) {
		while (have < w) { if (!left) { return; } acc |= (uint32_t) *p++ << have; have += 8; if (!--left) left = *p++; }
		uint32_t code = acc & ((1u << w) - 1); acc >>= w; have -= w;
		if (code == clear) { n = clear + 1; w = bits + 1; last = -1; c.clears++; continue; }
		if (code == clear + 1 || code > n) return;
		if (last < 0 && code >= clear) return;
		uint32_t s, from; if (code < clear) { s = 1; from = 0x80000000; c.lit++; } else { s = size[code]; from = place[code]; uint32_t d = codes - made[code]; c.d[d < 2 ? 0 : d < 5 ? 1 : d < 9 ? 2 : d < 17 ? 3 : d < 65 ? 4 : 5]++; }
		if (n >= 4096) c.full++;
		c.miss[0] += touch(0x10000000 + 8 * code); 
		if (code >= clear) { uint32_t m = 0; m = span(0x40000000 + from, 16); m += span(0x40000000 + from + 16, 16); c.miss[1] += m;
			/* The first 16 bytes come from more than one store that isn't in the cache yet, or behind one: stores of the last 8 / 24 codes */
			for (int k = 1; k <= 24 && k <= (int) codes; k++) if (from + 16 > starts[(codes - k) & 4095]) { if (k <= 8) c.failed++; c.near++; break; }
			for (uint32_t i = 32; i < s; i += 16) c.miss[2] += span(0x40000000 + from + i, 16); }
		c.miss[3] += span(0x40000000 + to, 32);
		c.wrong[0] += wrong(0, s > 32); if (s > 32) { c.longs++; c.wrong[1] += wrong(1, s > 64); if (s > 64) for (uint32_t i = 64;; i += 64) { int more = i < s - 64; c.wrong[2] += wrong(2, more); if (!more) break; } }
		c.wrong[3] += 0; c.s[s <= 1 ? 0 : s <= 4 ? 1 : s <= 8 ? 2 : s <= 16 ? 3 : s <= 32 ? 4 : s <= 64 ? 5 : s <= 128 ? 6 : 7]++;
		if (n < 4096) { n++; if (n < 4096) { } place[n & 4095] = to; size[n & 4095] = s + 1; made[n & 4095] = codes; if (n >> w && w < 12) w++; touch(0x10000000 + 8 * (n & 4095)); }
		starts[codes & 4095] = to; codes++; c.codes++; c.pixels += s; to += s; last = code;
	}
}
static void read_gif(const uint8_t *g, long n) {
	long p = 13; if (g[10] & 128) p += 3L << ((g[10] & 7) + 1);
	while (p < n && g[p] != 0x3b) {
		if (g[p] == 0x21) { p += 2; while (g[p]) p += g[p] + 1; p++; continue; }
		if (g[p] != 0x2c) return;
		uint32_t w = g[p + 5] | g[p + 6] << 8, h = g[p + 7] | g[p + 8] << 8; int f = g[p + 9]; p += 10; if (f & 128) p += 3L << ((f & 7) + 1);
		int bits = g[p++]; frame(g + p, bits, w * h, 0); while (g[p]) p += g[p] + 1; p++;
	}
}
static void show(const char *name, Count *a) {
	const double k = a->codes; printf("%-6s %6.0f %8.3f %6.1f %6.0f %5.1f |", name, a->frames, k / 1e6, a->pixels / k, k / (a->clears ? a->clears : 1), 100 * a->full / k);
	for (int i = 0; i < 8; i++) printf(" %4.1f", 100 * a->s[i] / k); printf(" | %4.1f", 100 * a->lit / k); for (int i = 0; i < 6; i++) printf(" %4.1f", 100 * a->d[i] / k);
	printf(" | %4.1f %4.1f | %5.3f %5.3f %5.3f %5.3f | %5.3f %5.3f %5.3f\n", 100 * a->failed / k, 100 * a->near / k, a->miss[0] / k, a->miss[1] / k, a->miss[2] / k, a->miss[3] / k, a->wrong[0] / k, a->wrong[1] / k, a->wrong[2] / k); }
int main(int argc, char **argv) {
	static Count all; puts("file   frames  codes,M px/code codes/clear full% | size 1 <=4 <=8 <=16 <=32 <=64 <=128 more, % | literal, entry made 1, 2-4, 5-8, 9-16, 17-64, more codes ago, % | first 16 bytes touch pixels of the last 8, 24 codes, % | misses/code: table, first 32, rest, stores | wrong/code: >32, >64, loop");
	out = 0;
	for (int i = 1; i < argc; i++) { FILE *f = fopen(argv[i], "rb"); long n = fread(file, 1, sizeof file, f); fclose(f); memset(&c, 0, sizeof c); read_gif(file, n); const char *b = strrchr(argv[i], '/'); char id[8] = { 0 }; strncpy(id, b ? b + 1 : argv[i], 3); show(id, &c); for (size_t k = 0; k < sizeof c / sizeof(double); k++) ((double *) &all)[k] += ((double *) &c)[k]; }
	show("all", &all);
}
