/* The orientation of a picture */
#include "exif.h"
#include "bytes.h"

static unsigned
read16(const uint8_t *p, int big)
{
	return big ? big16(p) : little16(p);
}

static uint32_t
read32(const uint8_t *p, int big)
{
	return big ? big32(p) : little32(p);
}

int
exif_orientation(const uint8_t *data, size_t length)
{
	/* "Exif", which only JPEG files have in front of it */
	if (length >= 6 && read32(data, 1) == 0x45786966 && !read16(data + 4, 1)) {
		data += 6;
		length -= 6;
	}
	if (length < 8)
		return 1;
	/* "MM" or "II", and 42 */
	const uint32_t order = read32(data, 1);
	const int big = order == 0x4d4d002a;
	if (!big && order != 0x49492a00)
		return 1;
	/* The first directory has the tag for the whole picture. */
	const size_t start = read32(data + 4, big);
	if (start > length - 2)
		return 1;
	const unsigned count = read16(data + start, big);
	size_t at = start + 2;
	for (unsigned i = 0; i < count && length - at >= 12; i++, at += 12)
	LOOP(
		writes(i, at)
		keeps(i <= count && at >= 2 && at <= length)
		lessens(count - i)
	)
	{
		/* Its number, a single short integer, and the value */
		const uint8_t *tag = data + at;
		if (read16(tag, big) == 0x112 && read16(tag + 2, big) == 3 && read32(tag + 4, big) == 1) {
			const unsigned value = read16(tag + 8, big);
			return value >= 1 && value <= 8 ? value : 1;
		}
	}
	return 1;
}
