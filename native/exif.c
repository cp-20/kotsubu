/* The orientation of a picture */
#ifdef CBMC
/* The result if exif_orientation() may end here, or -1 */
static int exif_ended;
#define EXIF_WRITES exif_ended
#define EXIF_ENDS_AS(gives, returned) gives((returned) == exif_ended)
#endif
#include "exif.h"
#include "bytes.h"
#ifdef CBMC
#include "proofs/memory/exif-says.h"
#endif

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
	only_proof(const uint8_t *const all = data; const size_t bytes = length;)
	/* "Exif", which only JPEG files have in front of it */
	if (length >= 6 && read32(data, 1) == 0x45786966 && !read16(data + 4, 1)) {
		data += 6;
		length -= 6;
	}
	only_proof(__CPROVER_assert(data == all + exif_says_skips(all, bytes) && length == bytes - exif_says_skips(all, bytes), "where the TIFF file begins");)
	only_proof(exif_ended = exif_says_order(data, length) ? -1 : 1;)
	if (length < 8)
		return 1;
	/* "MM" or "II", and 42 */
	const uint32_t order = read32(data, 1);
	const int big = order == 0x4d4d002a;
	only_proof(__CPROVER_assert(exif_says_order(data, length) == (big ? 1 : order == 0x49492a00 ? 2 : 0), "the order of the bytes");)
	if (!big && order != 0x49492a00)
		return 1;
	/* The first directory has the tag for the whole picture. */
	const size_t start = read32(data + 4, big);
	only_proof(__CPROVER_assert(exif_says_directory(data, length, big) == (start > length - 2 ? length : start), "the first directory");)
	only_proof(exif_ended = exif_says_directory(data, length, big) == length ? 1 : -1;)
	if (start > length - 2)
		return 1;
	const unsigned count = read16(data + start, big);
	size_t at = start + 2;
	only_proof(__CPROVER_assert(count == exif_says_two(data + start, big), "the number of its entries");)
	for (unsigned i = 0; i < count && length - at >= 12; i++, at += 12)
	LOOP(
		writes(i, at, exif_ended)
		keeps(i <= count && at >= 2 && at <= length && at == start + 2 + 12 * i && exif_ended == -1)
		lessens(count - i)
	)
	{
		/* Its number, a single short integer, and the value */
		const uint8_t *tag = data + at;
		only_proof(const uint32_t said = exif_says_entry(tag, big); exif_ended = said ? (int) said : -1;)
		if (read16(tag, big) == 0x112 && read16(tag + 2, big) == 3 && read32(tag + 4, big) == 1) {
			const unsigned value = read16(tag + 8, big);
			only_proof(__CPROVER_assert(said == (value >= 1 && value <= 8 ? value : 1), "the orientation in this entry");)
			return value >= 1 && value <= 8 ? value : 1;
		}
		only_proof(__CPROVER_assert(!said, "go on only behind another entry");)
	}
	only_proof(exif_ended = length - at < 12 || at - start - 2 == 12 * exif_says_two(data + start, big) ? 1 : -1;)
	return 1;
}
