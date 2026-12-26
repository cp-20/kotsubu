/* Write a lossless scan with arithmetic coding. libjpeg has table D.3 and
 * reads our Huffman file with exactly the same samples. It doesn't handle
 * the combination of lossless and arithmetic coding. */
typedef struct {
	File bytes;                    /* before stuffing zeros */
	uint32_t low, range;
	int used;
	uint8_t bins[158];             /* Table H.3 */
} Interval;

/* The bytes before the current interval. A carry can still change them. */
static void
interval_byte(Interval *a)
{
	if (a->low >> 24)
		for (size_t i = a->bytes.size; i > 0; i--)
			if (++a->bytes.data[i - 1])
				break;
	const uint8_t byte = a->low >> 16;
	append(&a->bytes, &byte, 1);
	a->low &= 65535;
	a->used = 0;
}

/* Select a subinterval for this bit, then double it until it is large
 * enough again (D.1). */
static void
write_decision(Interval *a, int index, int bit)
{
	uint8_t *const state = a->bins + index;
	const unsigned entry = jpeg_aritab[*state & 127], less = entry >> 16;
	const int common = (*state >> 7) == bit;
	a->range -= less;
	if (common && a->range >= 32768)
		return;
	if (common == (a->range < less)) {
		a->low += a->range;
		a->range = less;
	}
	*state = (*state & 128) ^ (common ? entry >> 8 & 127 : entry & 255);
	while (a->range < 32768) {
		a->range *= 2;
		a->low *= 2;
		if (++a->used == 8)
			interval_byte(a);
	}
}

/* A point of the final interval with as many trailing zeros as possible.
 * The decoder supplies whole bytes of zeros (D.1.8). */
static void
end_interval(Interval *a, File *file)
{
	const unsigned high = (a->low + a->range - 1) & ~65535u;
	a->low = (high < a->low ? high + 32768 : high) << (8 - a->used);
	interval_byte(a);
	a->low <<= 8;
	interval_byte(a);
	while (a->bytes.size && !a->bytes.data[a->bytes.size - 1])
		a->bytes.size--;
	for (size_t i = 0; i < a->bytes.size; i++) {
		const uint8_t out[2] = { a->bytes.data[i] };
		append(file, out, out[0] == 255 ? 2 : 1);
	}
	free(a->bytes.data);
	*a = (Interval) { .range = 65536 };
}

/* H.1.2.3: look up the differences at the neighboring samples in the
 * original channel. Their categories choose the statistics of this one. */
static int
category(const Channel *c, int x, int y, int first, int predictor, int middle, int bounds)
{
	if (x < 0 || y < first)
		return 0;
	const int16_t d = c->samples[y * c->w + x] - expected(c, x, y, y == first, predictor, middle);
	const int magnitude = abs(d);
	if (magnitude <= (1 << (bounds & 15)) / 2)
		return 0;
	return 1 + (d < 0) + 2 * (magnitude > (1 << (bounds >> 4)));
}

static void
write_change(Interval *a, int change, int left, int above)
{
	const int place = 20 * above + 4 * left;
	write_decision(a, place, change != 0);
	if (!change)
		return;
	const unsigned value = abs(change) - 1;
	write_decision(a, place + 1, change < 0);
	write_decision(a, place + 2 + (change < 0), value != 0);
	if (!value)
		return;
	const int high = 31 - __builtin_clz(value), start = above < 3 ? 100 : 129;
	for (int i = 0; i <= high; i++)
		write_decision(a, start + i, i != high);
	for (int i = high - 1; i >= 0; i--)
		write_decision(a, start + high + 14, value >> i & 1);
}
