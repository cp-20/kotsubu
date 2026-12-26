/* Do the real tables have what lane-tables.h says? For random codes, all windows and all numbers of bits */
#include <stdio.h>
#include <stdlib.h>
#define JPEG_SAYS
#include "../native/jpeg-steps.h"
static int any_window, any_code[13], any_symbol[13];
static uint64_t any_step[13], any_shown[13];
#include "../native/proofs/memory/lane-tables.h"
static uint32_t seed = 1;
static int some(int n) { seed = seed * 1103515245 + 12345; return (seed >> 8) % n; }
static void codes(Codes *c)
{
	memset(c, 0, sizeof(*c));
	int leaves[257] = { 0 }, n = 1, want = 2 + some(some(3) ? 20 : 250), even = some(2);
	while (n < want + 1) { int i = 0; if (even) { for (int j = 1; j < n; j++) if (leaves[j] < leaves[i]) i = j; } else i = some(n); if (leaves[i] >= 16) continue; leaves[n++] = ++leaves[i]; }
	int top = 0; for (int i = 0; i < n; i++) if (leaves[i] > leaves[top]) top = i;
	for (int i = 0; i < n; i++) if (i != top) c->counts[leaves[i]]++;
	for (int i = 0; i < 256; i++) c->symbols[i] = some(4) ? some(16) << 4 | some(11) : some(256);
	int code = 0, k = 0;
	for (int l = 1; l <= 16; l++) { c->offset[l] = k - code; code += c->counts[l]; k += c->counts[l]; c->limit[l] = code << (16 - l); code <<= 1; }
}
int main(void)
{
	static uint32_t t[4 * TABLE * 4], out[4 * TABLE * 4];
	long bad = 0, seen = 0, ready = 0, longer = 0, rests = 0;
	for (int round = 0; round < 400; round++) {
		Codes c; codes(&c); const Codes *p = &c;
		if (!CODES_READY(p)) continue;
		ready++;
		for (int wide = 0; wide < 2; wide++) {
			Most most[WINDOW + 1] = { { 0, 0 } };
			memset(t, 0xaa, sizeof(t)); fill_steps(t + ENTRIES(1), 1, 0, 0, wide);
			for (int left = 1; left < WINDOW; left++) code_steps(t + ENTRIES(1 << left), t, most, p, left, wide);
			code_steps(out, t, most, p, WINDOW, wide);
			Codes d; do codes(&d); while (!CODES_READY(&d)); for (int i = 0; i < 256; i++) d.symbols[i] = some(9) ? some(12) : some(40); const Codes *q = &d;
			static uint32_t zero[4 * TABLE], rest[4 * TABLE], later[4 * TABLE]; first_steps(zero, t, most, q, wide); rest_steps(rest, p, wide);
			for (int j = 0; j < 256; j++) copy_steps(later + ENTRIES(j * 16), t + ENTRIES(16), 16, most[4], 0, 0, new_step(LATER, LATER, 0, -2 * KIND, wide), wide);
			for (any_window = some(3); any_window < TABLE; any_window += 1 + some(5)) { for (int r = 1; r <= WINDOW; r++) {
				const int next = REST_NEXT(any_window, r); any_code[r] = 0;
				for (int l = 1; l <= r; l++) if (HAS_LENGTH(p, next, l)) { any_code[r] = l; any_symbol[r] = SYMBOL_OF(p, next, l); }
				const int b = ANY_BEHIND(r, wide), s = any_symbol[r], n = any_code[r];
				any_step[r] = n ? STEP_SAYS(s, n, r, any_step[b], any_shown[b], wide) : NO_STEP(p, r, wide);
				any_shown[r] = wide && n ? SHOWN_SAYS(any_window, s, n, r, any_step[b], any_shown[b], wide) : 0;
				const uint32_t *from = r == WINDOW ? out : t + ENTRIES(1 << r); const int at = PLACE_OF_REST(any_window, r);
				longer += !n && r == WINDOW && any_step[r]; seen++;
				if (!ANY_STEP_IS(r, p, wide) || STEP_IN(from, at, wide) != any_step[r] || (wide && SHOWN_IN(from, at) != any_shown[r])) {
					if (bad++ < 10) printf("wide %d r %d window %x code %d symbol %x: %llx %llx, said %llx %llx\n", wide, r, any_window, n, s, (long long) STEP_IN(from, at, wide), wide ? (long long) SHOWN_IN(from, at) : 0, (long long) any_step[r], (long long) any_shown[r]);
				}
				if (r < WINDOW && (PASSED_BY(any_step[r], wide) > most[r].passed || (wide && most[r].reach < SHOWN && any_shown[r] << 8 * most[r].reach))) { if (bad++ < 10) printf("most: wide %d r %d\n", wide, r); }
			}
			const int at = PLACE_OF_REST(any_window, WINDOW), ones = ONES_OF(p);
			int n = 0, s = 0; for (int l = 1; l <= WINDOW; l++) if (HAS_LENGTH(q, any_window << 4, l)) { n = l; s = SYMBOL_OF(q, any_window << 4, l); }
			const int b = n ? FIRST_LEFT(s, n) : 0; const uint64_t more = any_step[b], sh = any_shown[b];
			if (!ENTRY_IS(zero, at, n ? FIRST_SAYS(any_window, s, n, more, sh, wide) : UNKNOWN_STEP(wide), n ? FIRST_SHOWN(s, n, more, sh, wide) : 0, wide) && bad++ < 10) printf("first: wide %d window %x n %d size %d left %d: %llx not %llx\n", wide, any_window, n, s, b, (long long) STEP_IN(zero, at, wide), (long long) (n ? FIRST_SAYS(any_window, s, n, more, sh, wide) : 0));
			if (!COPY_IS(later, at, 0, 0, LATER_STEP(wide), any_step[4], any_shown[4], wide) && bad++ < 10) printf("later: wide %d\n", wide);
			if (ones >= 4 && ones < 12) { n = 0; const int next = BEHIND_ONES(any_window, ones); for (int l = WINDOW + 1; l <= 16; l++) if (HAS_LENGTH(p, next, l)) { n = l; s = SYMBOL_OF(p, next, l); }
				rests += !!n; if (!ENTRY_IS(rest, at, n ? REST_SAYS(s, n - ones, wide) : UNKNOWN_STEP(wide), n ? REST_SHOWN(s) : 0, wide) && bad++ < 10) printf("rest: wide %d window %x n %d symbol %x ones %d: %llx\n", wide, any_window, n, s, ones, (long long) STEP_IN(rest, at, wide)); }
			}
		}
	}
	printf("%ld codes, %ld entries, %ld of longer codes, %ld of rests, %ld wrong\n", ready, seen, longer, rests, bad);
	return !!bad;
}
