/* Exercise the functions proved with NumberWatch, including their observer,
 * against the values of number in Spec/WriterCodes.lean. All four writers
 * have private types, so writers.mjs compiles one at a time. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#define WRITER_SAYS
#if FAMILY == 1
#include "../../deflate-blocks.c"
#elif FAMILY == 2
#include "../../alpha-mask.c"
#elif FAMILY == 3
#include "../../jpeg-writer.c"
#elif FAMILY == 4
#include "../../vp8l-writer.c"
#endif

int
main(void)
{
	int size, n;
	unsigned count = 0;
	while (scanf("%d%d", &size, &n) == 2) {
		uint16_t ids[1304];
#if FAMILY != 3
		uint8_t widths[1304] = { 0 };
#endif
		uint32_t expected[1304];
#if FAMILY == 3
		Code t = { .symbols = n };
		uint32_t out[256];
#elif FAMILY == 4
		uint32_t totals[16] = { 0 }, out[WIDE_SYMBOLS] = { 0 };
#else
		uint16_t out[288] = { 0 };
#endif
		if (size < 1 || size > (FAMILY == 4 ? 1304 : FAMILY == 3 ? 256 : FAMILY == 2 ? 280 : 288) || n < 0 || n > size) {
			fprintf(stderr, "invalid table of %d symbols in %d entries after %u codes\n", n, size, count);
			return 1;
		}
		for (int i = 0; i < n; i++) {
			unsigned s, width;
			if (scanf("%u%u%u", &s, &width, &expected[i]) != 3 || s >= (unsigned) size || !width || width > (FAMILY == 3 ? 16 : 15)) {
				fprintf(stderr, "invalid symbol %d of %d after %u codes\n", i, n, count);
				return 1;
			}
			ids[i] = s;
#if FAMILY == 3
			t.symbol[i] = s;
			t.count[width]++;
#elif FAMILY == 4
			widths[i] = width;
			totals[width]++;
#else
			widths[s] = width;
#endif
		}
		for (int i = 0; i < n || (!i && !n); i++) {
			NumberWatch w;
			writer_symbol = n ? ids[i] : 0;
#if FAMILY == 1
			codes_from(widths, size, out, &w);
#elif FAMILY == 2
			order_codes(widths, size, out, &w);
#elif FAMILY == 3
			number_codes(&t, out, &w);
#else
			if (size == 19)
				make_length_codes(ids, n, widths, totals, out, &w);
			else if (size == 256)
				make_byte_codes(ids, n, widths, totals, out, &w);
			else if (size == 280)
				make_token_codes(ids, n, widths, totals, out, &w);
			else
				make_wide_codes(ids, n, widths, totals, out, &w);
#endif
			if (!n && w.seen)
				return 1;
			if (n && (!w.seen || expected[i] != w.word || out[ids[i]] != w.word)) {
				fprintf(stderr, "symbol %d of %d has %u in Lean, %u in the observer and %u in C\n",
					ids[i], size, expected[i], w.word, (unsigned) out[ids[i]]);
				return 1;
			}
		}
		count += n;
	}
	printf("%u\n", count);
	return 0;
}
