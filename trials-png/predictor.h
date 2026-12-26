/* A model of a branch predictor: a simple table, and five with tags for 2 to 64 branches of history (TAGE) */
#include <stdint.h>
#include <stddef.h>
static double events[64];
__attribute__((used, export_name("events_of"))) double *events_of(void) { return events; }
enum { P_TABLES = 5, P_BITS = 12 };
static struct { uint16_t tag; int8_t count; uint8_t use; } p_table[P_TABLES][1 << P_BITS];
static int8_t p_simple[4096];
static uint64_t p_past;
static uint32_t p_seed = 1;
static uint32_t p_mix(uint64_t x) { x *= 0x9E3779B97F4A7C15ull; x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ull; return x >> 32; }
/* Returns whether the branch was guessed wrong, and counts it as events[site] of events[site + 1] */
static inline int
guess(int site, int place, int taken)
{
	static const int lengths_[P_TABLES] = { 2, 6, 14, 30, 64 };
	const int id = site * 4 + place;
	int from = -1, at[P_TABLES], tag[P_TABLES], other = p_simple[id] >= 0, says = other;
	for (int i = 0; i < P_TABLES; i++) {
		const uint64_t past = lengths_[i] == 64 ? p_past : p_past & ((1ull << lengths_[i]) - 1);
		const uint32_t h = p_mix(past * 31 + id * 1000003ull + i);
		at[i] = h & ((1 << P_BITS) - 1), tag[i] = h >> 20 | 1;
		if (p_table[i][at[i]].tag == tag[i]) { other = says; from = i; says = p_table[i][at[i]].count >= 0; }
	}
	const int wrong = says != !!taken;
#define P_STEP(c, m) ((c) = taken ? (c) < (m) ? (c) + 1 : (c) : (c) > -(m) - 1 ? (c) - 1 : (c))
	if (from < 0) P_STEP(p_simple[id], 1);
	else { P_STEP(p_table[from][at[from]].count, 3); if (says != other) { uint8_t *u = &p_table[from][at[from]].use; if (!wrong) *u += *u < 3; else *u -= *u > 0; } }
	if (wrong && from < P_TABLES - 1) {
		p_seed = p_seed * 1103515245 + 12345;
		int put = 0;
		for (int i = from + 1 + (p_seed >> 30 == 0 && from < P_TABLES - 2); i < P_TABLES && !put; i++)
			if (!p_table[i][at[i]].use) { p_table[i][at[i]].tag = tag[i]; p_table[i][at[i]].count = taken ? 0 : -1; put = 1; }
			else p_table[i][at[i]].use--;
	}
	p_past = p_past << 1 | !!taken;
	events[site] += wrong;
	events[site + 1]++;
	return wrong;
}
