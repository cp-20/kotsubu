/* The reader of the orientation, with directories that have it anywhere */
#include "../exif.h"
#include "check.h"

static uint8_t data[1 << 12];
static size_t length;
static int big;

static void
add(uint32_t v, int bytes)
{
	for (int i = 0; i < bytes; i++)
		data[length++] = v >> 8 * (big ? bytes - 1 - i : i);
}

/* A copy without anything behind it */
static int
read_exact(size_t n)
{
	uint8_t *copy = malloc(n);
	memcpy(copy, data, n);
	const int found = exif_orientation(copy, n);
	free(copy);
	return found;
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 20000);
	for (int i = 0; i < count; i++) {
		length = 0;
		big = some(2);
		if (some(2)) {
			memcpy(data, "Exif\0\0", 6);
			length = 6;
		}
		const size_t start = length;
		add(big ? 0x4d4d : 0x4949, 2);
		add(42, 2);
		const uint32_t gap = some(3) ? 0 : some(50);
		add(8 + gap, 4);
		for (uint32_t k = 0; k < gap; k++)
			add(some(256), 1);
		/* Only the first tag with the right type and count tells it. */
		const unsigned tags = some(20);
		int expected = 0;
		size_t end = length;
		add(tags, 2);
		for (unsigned k = 0; k < tags; k++) {
			const unsigned tag = some(3) ? some(65536) : 0x112, type = some(4) ? 3 : some(13), values = some(5) ? 1 : some(3), v = some(10);
			add(tag, 2);
			add(type, 2);
			add(values, 4);
			add(v, 2);
			if (!expected && tag == 0x112 && type == 3 && values == 1) {
				expected = v >= 1 && v <= 8 ? v : 1;
				end = length + 2;
			}
			add(some(65536), 2);
		}
		if (!expected)
			expected = 1;
		if (read_exact(length) != expected)
			fail("orientation %d instead of %d", read_exact(length), expected);
		/* Without the end of its directory entry, there is none. */
		const size_t part = some(end);
		if (read_exact(part) != 1 && part < end)
			fail("orientation from %zu of %zu bytes", part, end);
		/* Damage it. */
		data[some(length)] = some(256);
		data[start + some(8)] = some(256);
		const int found = read_exact(some(length + 1));
		if (found < 1 || found > 8)
			fail("orientation %d", found);
	}
	return finish();
}
