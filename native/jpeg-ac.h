/* Fast AC symbols for the sequential decoder in libjpeg-turbo 3.1.3.
 * The caller has already run jpeg_make_d_derived_tbl() on this table.
 * Codes needing more bits use the library's normal decoder.
 */
#ifndef AC_BITS
#define AC_BITS 10
#endif
#if AC_BITS < 8 || AC_BITS > 12
#error "AC lookup width must be 8 to 12 bits"
#endif

typedef unsigned int ac_entry;
typedef ac_entry ac_table[1 << AC_BITS];

/* Entry bits: [31:16] signed coefficient, [11:5] preceding zeros,
 * [4:0] bits to consume (code plus magnitude), 0 for a slow lookup.
 * For EOB set the run to 64, which terminates the current block.
 */
static void
build_ac_table(ac_table table, const JHUFF_TBL *htbl)
{
	unsigned code = 0, symbol = 0;

	memset(table, 0, sizeof(ac_table));
	for (int len = 1; len <= AC_BITS; len++) {
		code *= 2;
		for (unsigned i = 0; i < htbl->bits[len]; i++, code++) {
			int rs = htbl->huffval[symbol++];
			int run = rs >> 4;
			int n = rs & 15;
			int total = len + n;
			if (total > AC_BITS)
				continue;
			if (n == 0 && run != 15)
				run = 64;
			unsigned copies = 1u << (AC_BITS - total);
			for (int v = 0; v < (1 << n); v++) {
				int coeff = n && v < (1 << (n - 1)) ? v + 1 - (1 << n) : v;
				ac_entry entry = ((ac_entry) coeff << 16) | (run << 5) | total;
				unsigned first = ((code << n) | v) * copies;
				for (unsigned j = 0; j < copies; j++)
					table[first + j] = entry;
			}
		}
	}
}
