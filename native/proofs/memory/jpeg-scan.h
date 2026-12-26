/* What the bytes of a JPEG scan are, for the proofs of ../../jpeg-bits.h and ../../jpeg-lanes.h.
 *
 * A byte FF of the data has a zero behind it in the file, and restart markers stand between the
 * segments of a scan. The program here goes through the file step by step: it's allCoded() in
 * ../Spec/JpegMarkers.lean, and Lean proves that. The readers call it for each piece that they copy.
 * The compiler doesn't see that, and nothing else changes these variables. The promises say that the
 * bytes in memory are those of the program, in the opposite order. */
#pragma once

/* Any byte of the scan, counted from its first one, with all segments behind each other */
anything(any_scan_byte);
/* Any restart marker, counted from 0 */
anything(any_mark);
/* Any place in the file, and any of the markers that a reader has in its list */
anything(any_place);
anything(any_listed);

enum { SCAN_READING, SCAN_MARKER, SCAN_OVER, SCAN_WRONG };
static struct {
	uint32_t at;                 /* the next byte of the file */
	uint32_t passed;             /* So many bytes of the scan are in front of it, */
	uint32_t first;              /* and so many in front of this segment. */
	uint32_t marks, marked;      /* restart markers so far, and `passed` at marker any_mark */
	int value;                   /* byte any_scan_byte, if it has passed */
	int status;
} said_scan;
/* What changes inside of a segment */
#define SCAN_READS said_scan.at, said_scan.passed, said_scan.value, said_scan.status
#define SCAN_BYTE ((uint32_t) any_scan_byte)
#define SCAN_PLACE ((uint32_t) any_place)
/* This is true unless the file breaks a rule. */
#define SCAN_KNOWN(...) (said_scan.status == SCAN_WRONG || (__VA_ARGS__))
/* What is always true in a file with so many bytes */
#define SCAN_NUMBERS(size) (said_scan.status >= SCAN_READING && said_scan.status <= SCAN_WRONG && said_scan.first <= said_scan.passed && \
	said_scan.passed <= said_scan.at && said_scan.at <= (size) && said_scan.marks <= said_scan.at && \
	(said_scan.marks <= (uint32_t) any_mark || said_scan.marked <= said_scan.passed) && said_scan.value >= 0 && said_scan.value <= 255)

/* Each byte of the scan from `first` on that belongs into the memory between `end` and `top` is there. The next one
 * that comes goes in front of `end`. */
#define SCAN_HOLDS(memory, end, top, first, flip) SCAN_KNOWN(SCAN_BYTE < (first) || !SCAN_IN_MEMORY(end, top) || \
	(memory)[SCAN_IN_MEMORY(end, top) ? (end) + (said_scan.passed - 1 - SCAN_BYTE) : (end)] == (said_scan.value ^ (flip)))
#define SCAN_IN_MEMORY(end, top) (SCAN_BYTE < said_scan.passed && said_scan.passed - 1 - SCAN_BYTE < (uint32_t) ((top) - (end)))
/* Marker any_mark is one of these. Its place in the list, and what stands there */
#define SCAN_LISTED(n) ((uint32_t) any_mark < said_scan.marks && said_scan.marks - 1 - (uint32_t) any_mark < (n))
#define SCAN_INDEX(n) ((n) - (said_scan.marks - (uint32_t) any_mark))
#define SCAN_IN_FRONT(filled) ((filled) + said_scan.marked - said_scan.passed)
/* The last n restart markers are in the list, each with the number of those bytes in front of it which are in memory. */
#define SCAN_MARKS(n, list, filled) SCAN_KNOWN(!SCAN_LISTED(n) || (said_scan.marked <= said_scan.passed && said_scan.passed - said_scan.marked <= (filled) && \
	(list)[SCAN_LISTED(n) ? SCAN_INDEX(n) : 0] == SCAN_IN_FRONT(filled)))
/* If this number is at place i, the list is in order there. */
#define SCAN_MARK_AT(i, number, n, filled) ((number) <= (filled) && (!SCAN_LISTED(n) || \
	((uint32_t) (i) >= SCAN_INDEX(n) ? (number) >= SCAN_IN_FRONT(filled) : (number) <= SCAN_IN_FRONT(filled))))
#define SCAN_IN_ORDER(n, list, filled) SCAN_KNOWN((uint32_t) any_listed >= (n) || \
	SCAN_MARK_AT(any_listed, (list)[(uint32_t) any_listed < (n) ? (uint32_t) any_listed : 0], n, filled))
/* Nothing is left but FF. They can become a byte or a marker if more of the file comes. */
#define SCAN_ONLY_FF(data, from, size) (SCAN_PLACE < (from) || SCAN_PLACE >= (size) || (data)[SCAN_PLACE < (size) ? SCAN_PLACE : 0] == 0xff)

/* This is true for each of 4, 16 or 64 numbers from i on. z3 takes much longer for every(). */
#define SCAN_4(says, i, ...) (says(i, __VA_ARGS__) && says((i) + 1, __VA_ARGS__) && says((i) + 2, __VA_ARGS__) && says((i) + 3, __VA_ARGS__))
#define SCAN_16(says, i, ...) (SCAN_4(says, i, __VA_ARGS__) && SCAN_4(says, (i) + 4, __VA_ARGS__) && SCAN_4(says, (i) + 8, __VA_ARGS__) && SCAN_4(says, (i) + 12, __VA_ARGS__))
#define SCAN_64(says, i, ...) (SCAN_16(says, i, __VA_ARGS__) && SCAN_16(says, (i) + 16, __VA_ARGS__) && SCAN_16(says, (i) + 32, __VA_ARGS__) && SCAN_16(says, (i) + 48, __VA_ARGS__))
/* Byte i of a group of n was copied in the opposite order, and isn't FF if it's one of the first `whole`. */
#define SCAN_COPIED(i, out, from, n, flip, whole) ((out)[(n) - 1 - (i)] == ((from)[i] ^ (flip)) && ((uint32_t) (i) >= (whole) || (from)[i] != 0xff))

/* Whole bytes: none of the next n is FF. This holds for each of them, because it does for any place. */
static void
jpeg_says_run(const uint8_t *data, size_t size, uint32_t n)
{
	if (said_scan.status == SCAN_WRONG)
		return;
	__CPROVER_assert(said_scan.status == SCAN_READING && n <= size - said_scan.at, "the bytes belong to this segment");
	__CPROVER_assert(SCAN_PLACE < said_scan.at || SCAN_PLACE - said_scan.at >= n || data[SCAN_PLACE] != 0xff, "none of them is FF");
	if (SCAN_BYTE - said_scan.passed < n)
		said_scan.value = data[said_scan.at + (SCAN_BYTE - said_scan.passed)];
	said_scan.at += n;
	said_scan.passed += n;
}

/* An FF, and the next byte that isn't one: a zero, or the code of a marker */
static void
jpeg_says_end(const uint8_t *data, size_t size, uint32_t next)
{
	if (said_scan.status == SCAN_WRONG)
		return;
	__CPROVER_assert(said_scan.status == SCAN_READING && next > said_scan.at && next < size && data[next] != 0xff, "there is another byte behind it");
	__CPROVER_assert(SCAN_PLACE < said_scan.at || SCAN_PLACE >= next || data[SCAN_PLACE] == 0xff, "everything in front of that is FF");
	if (data[next]) {
		said_scan.at = next;
		said_scan.status = SCAN_MARKER;
	}
	else if (next != said_scan.at + 1)
		/* There may be more of them in front of a marker only. */
		said_scan.status = SCAN_WRONG;
	else {
		if (said_scan.passed == SCAN_BYTE)
			said_scan.value = 0xff;
		said_scan.at = next + 1;
		said_scan.passed++;
	}
}

/* What the marker says: the next segment, or the end of the scan */
static void
jpeg_says_segment(const uint8_t *data, size_t size)
{
	if (said_scan.status == SCAN_WRONG)
		return;
	__CPROVER_assert(said_scan.status == SCAN_MARKER && said_scan.at < size, "the reader is at a marker");
	const uint8_t code = data[said_scan.at];
	if (code < 0xd0 || code > 0xd7)
		said_scan.status = SCAN_OVER;
	else if (code != 0xd0 + said_scan.marks % 8)
		said_scan.status = SCAN_WRONG;
	else {
		if (said_scan.marks == (uint32_t) any_mark)
			said_scan.marked = said_scan.passed;
		said_scan.marks++;
		said_scan.at++;
		said_scan.first = said_scan.passed;
		said_scan.status = SCAN_READING;
	}
}

/* Before marker i of the list is used. What is promised about any of them is true for this one, too. */
static void
jpeg_says_listed(uint32_t i, uint32_t number, uint32_t n, uint32_t filled)
{
	__CPROVER_assert(i != (uint32_t) any_listed || SCAN_KNOWN(SCAN_MARK_AT(i, number, n, filled)), "the markers are in order");
#ifdef CBMC
	__CPROVER_assume(SCAN_KNOWN(SCAN_MARK_AT(i, number, n, filled)));
#endif
}
