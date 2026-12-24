/* The directory at the start of a TIFF file, or of a BigTIFF file, which has larger numbers */
#include "tiff-tags.h"
#include <tiff.h>
#include "../geometry.h"

enum {
	MOST_TAGS = 4096,            /* libtiff refuses more. */
	MOST_VALUES = 16384,
};

static const uint16_t known[] = {
	/* The picture and its samples */
	TIFFTAG_IMAGEWIDTH, TIFFTAG_IMAGELENGTH, TIFFTAG_IMAGEDEPTH, TIFFTAG_ORIENTATION, TIFFTAG_PHOTOMETRIC,
	TIFFTAG_PLANARCONFIG, TIFFTAG_SAMPLESPERPIXEL, TIFFTAG_BITSPERSAMPLE, TIFFTAG_SAMPLEFORMAT, TIFFTAG_DATATYPE,
	TIFFTAG_EXTRASAMPLES, TIFFTAG_MATTEING,
	/* Where its data is */
	TIFFTAG_STRIPOFFSETS, TIFFTAG_STRIPBYTECOUNTS, TIFFTAG_ROWSPERSTRIP, TIFFTAG_TILEOFFSETS, TIFFTAG_TILEBYTECOUNTS,
	TIFFTAG_TILEWIDTH, TIFFTAG_TILELENGTH, TIFFTAG_TILEDEPTH,
	/* How it is compressed */
	TIFFTAG_COMPRESSION, TIFFTAG_PREDICTOR, TIFFTAG_FILLORDER, TIFFTAG_GROUP3OPTIONS, TIFFTAG_GROUP4OPTIONS,
	TIFFTAG_JPEGTABLES, TIFFTAG_JPEGPROC, TIFFTAG_JPEGIFOFFSET, TIFFTAG_JPEGIFBYTECOUNT, TIFFTAG_JPEGRESTARTINTERVAL,
	TIFFTAG_JPEGQTABLES, TIFFTAG_JPEGDCTABLES, TIFFTAG_JPEGACTABLES,
	/* Its colors */
	TIFFTAG_COLORMAP, TIFFTAG_INKSET, TIFFTAG_WHITEPOINT, TIFFTAG_YCBCRCOEFFICIENTS, TIFFTAG_YCBCRSUBSAMPLING,
	TIFFTAG_YCBCRPOSITIONING, TIFFTAG_REFERENCEBLACKWHITE, TIFFTAG_ICCPROFILE,
};
enum { KINDS = sizeof(known) / sizeof(known[0]) };
_Static_assert(KINDS <= 64, "Each kind has a bit.");

/* A number of 2, 4 or 8 bytes */
static uint64_t
number(const uint8_t *p, int size, int big)
PROMISE(
	needs(size >= 2 && size <= 8 && object(p, size))
	writes()
)
{
	uint64_t v = 0;
	for (int i = 0; i < size; i++)
	COUNTS(i, size, v)
		v = v << 8 | p[big ? i : size - 1 - i];
	return v;
}

static void
put_number(uint8_t *p, int size, int big, uint64_t v)
PROMISE(
	needs(size >= 2 && size <= 8 && object(p, size))
	writes(bytes(p, size))
)
{
	for (int i = 0; i < size; i++, v >>= 8)
	COUNTS(i, size, v, bytes(p, size))
		p[big ? size - 1 - i : i] = v;
}

/* The most values that a tag can have */
static uint64_t
most_values(unsigned tag, unsigned type)
{
	switch (tag) {
	case TIFFTAG_STRIPOFFSETS:
	case TIFFTAG_STRIPBYTECOUNTS:
	case TIFFTAG_TILEOFFSETS:
	case TIFFTAG_TILEBYTECOUNTS:
		/* libtiff takes only as many as the picture has strips or tiles. */
		return UINT64_MAX;
	case TIFFTAG_ICCPROFILE:
		return type == TIFF_BYTE || type == TIFF_UNDEFINED ? MOST_PROFILE : 0;
	default:
		return MOST_VALUES;
	}
}

int
tiff_tags(uint8_t *file, size_t size)
{
	if (size < 16)
		return 1;
	const int big = file[0] == 'M', large = number(file + 2, 2, big) == 43;
	/* The bytes of an offset, of the number of tags, and of a tag: what it is, the type and
	 * the number of its values, and the values or their offset */
	const int offset = large ? 8 : 4, head = large ? 8 : 2, entry = 4 + 2 * offset;
	const uint64_t start = number(file + (large ? 8 : 4), offset, big);
	if (start > size - head)
		return 1;
	const uint64_t count = number(file + start, head, big);
	size_t from = start + head, to = from;
	if (count > MOST_TAGS || count * entry > size - from)
		return 1;
	const size_t end = from + count * entry;
	uint64_t seen = 0;
	int kept = 0;
	for (; end - from >= entry; from += entry)
	LOOP(
		writes(from, to, seen, kept, whole(file))
		keeps(to >= entered(from) && to <= from && from <= end && (to == from || from - to >= entry))
		keeps(kept >= 0 && kept <= from - entered(from))
		lessens(end - from)
	)
	{
		const unsigned tag = number(file + from, 2, big), type = number(file + from + 2, 2, big);
		const uint64_t values = number(file + from + 4, offset, big), place = number(file + from + 4 + offset, offset, big);
		int k = 0;
		while (k < KINDS && known[k] != tag)
		COUNTS(k, KINDS)
			k++;
		if (k == KINDS || seen >> k & 1)
			continue;
		seen |= 1ull << k;
		if (values > most_values(tag, type)) {
			/* A profile that is too large is ignored, and there are no pictures with such a
			 * palette. */
			if (tag != TIFFTAG_ICCPROFILE && tag != TIFFTAG_COLORMAP)
				return 0;
			continue;
		}
		put_number(file + to, 2, big, tag);
		put_number(file + to + 2, 2, big, type);
		put_number(file + to + 4, offset, big, values);
		put_number(file + to + 4 + offset, offset, big, place);
		to += entry;
		kept++;
	}
	if (to < from) {
		put_number(file + start, head, big, kept);
		/* There is no other directory. */
		put_number(file + to, offset, big, 0);
	}
	return 1;
}
