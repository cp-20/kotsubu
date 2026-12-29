/* Compress rows of pixels in the format of zlib. See
 * https://www.rfc-editor.org/rfc/rfc1950 and rfc1951. */
#pragma once
#include "deflate-blocks.h"
#include "lines.h"
#include "simd.h"
#ifdef CBMC
#include "deflate-paths.h"
#endif

/* The largest n for deflate_room(): the longest row of a picture */
enum { DEFLATE_ROOM = 8192 * 4 + 1 };

/* What rows are like: pixels as they are, which often appear again, or what a
 * filter leaves of them, which is mostly new. */
enum Rows { PLAIN, FILTERED };
/* After deflate_thoroughly(), so many bytes have a path of their own. */
enum { PATH_PIECE = 32768 };
/* Look a bit further for matches, and also end blocks where that makes the data shorter */
enum Patience { HURRIED, SEARCHING, PATIENT };

enum {
	/* How far back matches can start */
	HISTORY = 1 << 15,
	/* The data begins here. So the search never has to check whether it looks
	 * at something before the window. */
	BEGIN = HISTORY + VECTOR,
	/* The search also looks at so many bytes behind the end. */
	BEHIND = 2 * VECTOR,
	/* The window moves by so much. The tables have the low 16 bits of places
	 * in it, so they stay right. */
	MOVE = 1 << 16,
	WINDOW = BEGIN + MOVE + DEFLATE_ROOM,
	/* The sizes of the tables */
	ONE_BITS = 12, SERIES_BITS = 10, LONG_BITS = 12, MARK_BITS = 13,
	WAYS = 8,
	FOUND = DEFLATE_ROOM + 7,
};

/* About how many bits everything takes. Literals count in quarters of a bit,
 * matches in halves. */
typedef struct {
	/* Literals by their distance to one of two values which have short codes.
	 * The last entry is for all others. */
	vec first, second;             /* these values */
	vec by_first, by_second;
	vec lengths;                   /* for matches of 1 to 16 bytes */
	uint8_t distances[16];         /* by the highest bit of the distance - 1 */
	/* What each length costs, in quarters of a bit. Those around them are never cheap. */
	uint8_t by_length[VECTOR + LITERALS + VECTOR];
} Costs;

typedef struct {
	/* Where the same bytes were seen last: one pixel, or four of them */
	uint16_t one[1 << ONE_BITS], four[1 << LONG_BITS];
	/* The last places of a series of two or four pixels, with 16 bits of their
	 * hashes. The newest one is the first. */
	uint16_t hashes[1 << SERIES_BITS][WAYS], places[1 << SERIES_BITS][WAYS];
	/* What scan() saw last: a place, and 16 bits of the hash above it */
	uint32_t marks[1 << MARK_BITS];
	uint32_t compared;             /* the places of a series to look at: a bit for each byte */
} Tables;

typedef struct {
	uint8_t *window;               /* WINDOW + BEHIND bytes */
	Tables *tables;
	/* What scan() found in a row: the distances, and the places above them */
	uint32_t *found;               /* FOUND of them */
	Costs costs;
	size_t filled, at;             /* The window up to `at` was searched. */
	size_t oldest;                 /* where the data in the window starts */
	size_t block_at;               /* where that of the block starts, or 0 if this has left the window */
	size_t priced;                 /* costs.by_length is from so many matches. */
	size_t row, row_at;            /* bytes in a row, and where this one starts */
	size_t up;                     /* the distance to the pixels above */
	size_t first_end;              /* of the first row, until it is done */
	int unit;                      /* bytes in a pixel */
	int begun;
	enum Rows kind;                /* of the last rows */
	int copied;                    /* A good part of the last rows was a copy. */
	enum Patience patient;         /* see deflate_patiently() */
	int quick;                     /* see deflate_quickly() */
	unsigned turn;                 /* If quick: how often search_photo() had to work */
	int few;                       /* and if it found little */
	int found_some;                /* At least a quarter of the last rows was a copy. */
	int repeated;                  /* The last match is a whole row that was there before. */
	struct Paths *paths;           /* for deflate_thoroughly() */
	int thorough, started;         /* Rows wait for the cheapest path. The tables of paths have something. */
	size_t all, done, searched;    /* bytes of the data, of those with a path, and the places in them with a search */
	uint32_t adler;
	Uses before;                   /* what to expect in a new block */
	Block block;
#if defined(CBMC) && defined(FOLLOWS_LISTS)
	/* See proofs/memory/list.h: byte x of the window is byte base + x of the data, and the list begins at `start` there. */
	size_t base, start;
#endif
} Deflater;

#if defined(CBMC) && defined(FOLLOWS_LISTS)
#include "proofs/memory/list.h"
/* The proofs of deflate.c also follow what the list stands for. All of this is about numbers that only exist there.
 * The block has everything from its start up to d->at, and the window has the data. */
#define BLOCK_STANDS(d) (STANDS_FOR((d)->block.list, (d)->block.literals, (d)->block.count, (d)->block.run, (d)->block.literal_count, (d)->start, (d)->base + (d)->at) && \
	WINDOW_IS((d)->window, (d)->base, (d)->oldest, (d)->filled))
/* A block can also be the bytes from block_at on, and a repeated row can still get longer. */
#define FOLLOWED(d) (BLOCK_STANDS(d) && ((d)->block_at < (d)->oldest || (d)->base + (d)->block_at == (d)->start) && \
	(!(d)->repeated || (d)->row >= LONGEST || DISTANCE_OF((d)->block.list[(d)->block.count - 1]) == (d)->row))
/* Only matches that were counted already have marks. */
#define UNMOVED(d) NO_MARKS((d)->block.list, (d)->block.listed, (d)->block.count)
/* There is something at the distances that the search always tries: a pixel before, and the row above. */
#define ROWS_RIGHT(d) ((!(d)->begun || (d)->at - (d)->oldest >= (size_t) (d)->unit) && UP_RIGHT(d) && ((d)->up == (d)->row || ZERO_ROW(d)))
#define UP_RIGHT(d) ((d)->up >= (d)->row && ((d)->at - (d)->oldest >= ((d)->up <= HISTORY ? (d)->up : HISTORY) || ((d)->up == (d)->row && (d)->first_end == (d)->oldest + (d)->row)))
/* The last row has only zeros behind its first byte. */
anything(any_zero);
#define ZERO_ROW(d) ((d)->filled - (d)->oldest >= (d)->row && whichever(any_zero, (int) (d)->row - 1, (d)->window[(d)->filled - 1 - any_zero] == 0))
/* The data begins at the start of the window, and nothing was written yet. */
#define AT_START(d) (WINDOW_STARTS(d) && (d)->start == 0)
#define WINDOW_STARTS(d) ((d)->oldest == BEGIN && (d)->base + BEGIN == 0)
/* Everything up to d->at was written. */
#define ALL_WRITTEN(d) ((d)->start == (d)->base + (d)->at)
/* The next n bytes in the window are those of the data. All of it is less than 2^29 bytes. */
#define NEXT_BYTES(d, n) (DATA_PLACE((d)->base + (d)->filled + (n)) && WINDOW_IS((d)->window, (d)->base, (d)->filled, (d)->filled + (n)))
#define NEXT_PLACES(d, n) DATA_PLACE((d)->base + (d)->filled + (n))
#define LIST_THERE(d) (object((d)->block.literals, LITERAL_ROOM + VECTOR) && object((d)->block.list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && \
	(d)->block.count <= SEQUENCES + MORE_SEQUENCES && (d)->block.literal_count <= LITERAL_ROOM && (d)->block.run <= (d)->block.literal_count)
/* Every byte is still at the same place in the data. */
#define FROM_BEFORE(d) ((d)->base + (d)->filled == before((d)->base) + before((d)->filled))
/* The next row of the data is this byte and then zeros. */
#define NEXT_IS_SAME(d, first) (NEXT_PLACES(d, (d)->row) && whichever(any_place, (int) (d)->row, DATA((d)->base + (d)->filled + any_place) == (any_place ? 0 : (first))))
#define ALSO_START(d) , (d)->start
#define ALSO_BASE(d) , (d)->base
#else
#define FOLLOWED(d) 1
#define UNMOVED(d) 1
#define ALL_WRITTEN(d) 1
#define ROWS_RIGHT(d) 1
#define AT_START(d) 1
#define NEXT_BYTES(d, n) 1
#define NEXT_PLACES(d, n) 1
#define LIST_THERE(d) 1
#define NEXT_IS_SAME(d, first) 1
#define FROM_BEFORE(d) 1
#define ALSO_START(d)
#define ALSO_BASE(d)
#endif

/* In promises: the blocks of memory, */
#define DEFLATER(d) (object((d)->window, WINDOW + BEHIND) && object((d)->tables, sizeof(Tables)) && object((d)->found, 4 * FOUND))
#define BUFFERS(d) (DEFLATER(d) && object((d)->block.literals, LITERAL_ROOM + VECTOR) && \
	object((d)->block.list, (SEQUENCES + MORE_SEQUENCES) * sizeof(Sequence)) && object((d)->block.bits.packed, PACKED + SPARE))
/* and what is true about the places in the window. All that isn't searched yet could
 * become literals. A match which can get longer isn't counted yet. */
#define PLACED(d) (PLACES(d) && (d)->block.literal_count <= LITERAL_ROOM - ((d)->filled - (d)->at))
#define PLACES(d) ((d)->oldest >= VECTOR && (d)->oldest <= BEGIN && (d)->at >= BEGIN && (d)->at <= (d)->filled && (d)->filled <= WINDOW && \
	(d)->row > (size_t) (d)->unit && (d)->row <= DEFLATE_ROOM && (d)->unit >= 1 && (d)->unit <= 4 && \
	(d)->row_at <= (d)->at && (d)->at - (d)->row_at < (d)->row && (d)->block_at <= (d)->at && (d)->up >= 1 && \
	(!(d)->repeated || (d)->block.listed < (d)->block.count))
#define WRITER(d) (OPEN_WRITER(d) && UNMOVED(d))
#define OPEN_WRITER(d) (COUNTED_OPEN(&(d)->block) && UNMARKED(d) && FROM_START(d) && BITS(&(d)->block.bits, PACKED / 2) && object((d)->block.bits.to, sizeof(Output)) && FOLLOWED(d))
/* Only a patient writer moves ends, which leaves marks in the list. */
#define UNMARKED(d) ((d)->patient || SEQUENCES_RIGHT((d)->block.list, (d)->block.count))
/* Only write_parts() begins to write somewhere else. */
#define FROM_START(d) ((d)->block.first == 0 && (d)->block.first_literal == 0)
#define NEW_RESULTS(d) (d)->block.literal_count, (d)->block.count, (d)->block.run, whole((d)->block.literals), whole((d)->block.list)
#define NEW_BLOCK(d) NEW_RESULTS(d), (d)->block.uses, (d)->block.sampled, (d)->block.counted, (d)->block.listed, \
	(d)->block.first, (d)->block.first_literal, (d)->before, (d)->repeated, (d)->block_at, NEW_FILE(&(d)->block.bits) ALSO_START(d)
#define NEW_START(d) (d)->filled, (d)->at, (d)->row_at, (d)->oldest, (d)->block_at, (d)->row, (d)->up, (d)->unit, (d)->first_end, \
	(d)->begun, (d)->copied, (d)->patient, (d)->quick, (d)->turn, (d)->few, (d)->found_some, (d)->priced, (d)->repeated, (d)->adler, (d)->block.literal_count, (d)->block.count, (d)->block.run, \
	(d)->block.first_literal, (d)->block.first, \
	(d)->block.counted, (d)->block.listed, (d)->block.sampled, (d)->block.uses, whole((d)->tables), NEW_BITS(&(d)->block.bits), \
	(d)->block.bits.crc, (d)->block.bits.measures, (d)->block.bits.measured, (d)->block.bits.left, (d)->thorough, (d)->started, pointer((d)->block.bits.to) ALSO_START(d) ALSO_BASE(d)
#define NEW_ROWS(d) (d)->turn, (d)->few, (d)->filled, (d)->at, (d)->row_at, (d)->oldest, (d)->up, (d)->first_end, (d)->begun, (d)->kind, (d)->copied, (d)->found_some, (d)->adler, \
	(d)->costs, (d)->priced, NEW_BLOCK(d), whole((d)->tables), whole((d)->found), whole((d)->window)
/* For callers that do a lot with it: everything changes, but the buffers stay where they
 * are. */
#define ALL_OF(d) whole(d), whole((d)->window), whole((d)->tables), whole((d)->found), \
	whole((d)->block.literals), whole((d)->block.list), whole((d)->block.bits.packed)
#define SAME(p) points(p, before(p))
#define SAME_BUFFERS(d) (SAME((d)->window) && SAME((d)->tables) && SAME((d)->found) && \
	SAME((d)->block.literals) && SAME((d)->block.list) && SAME((d)->block.bits.packed))
#define SAME_PATHS(d) ((d)->paths == before((d)->paths))
/* After a function that can call deflate_thoroughly() */
#define PATHS_KNOWN(d) ((d)->paths ? PATHS_THERE(d) : missing((d)->paths))
/* The same in a loop */
#define STAYS(p) points(p, entered(p))
#define BUFFERS_STAY(d) (STAYS((d)->window) && STAYS((d)->tables) && STAYS((d)->found) && \
	STAYS((d)->block.literals) && STAYS((d)->block.list) && STAYS((d)->block.bits.packed))
/* Between two calls */
#define READY(d) (PLACED(d) && (d)->at == (d)->filled && (d)->thorough == 0)
/* The same after deflate_thoroughly(), as long as rows wait for a path. They have a block of their own at first. */
#define PATHS_THERE(d) (object((d)->paths, sizeof(Paths)) && PATHS((d)->paths))
#define WAITING(d) (WALKING(d) && (d)->thorough == 1 && (d)->filled - (d)->at < PATH_PIECE && \
	((d)->at == (d)->filled || (d)->filled - (d)->oldest >= (d)->row) && ((d)->started || ((d)->at == BEGIN && (d)->oldest == BEGIN)))
#define WALKING(d) (PLACES(d) && FITS(d) && (d)->patient && !(d)->repeated && (d)->up == (d)->row && (d)->first_end <= WINDOW && (d)->block.count < SEQUENCES && (d)->block.literal_count < LITERAL_ROOM)
/* What the path changes, too */
#define NEW_WALK(d) (d)->thorough, (d)->started, (d)->done, (d)->searched, NEW_PATHS((d)->paths)
/* 0: the usual search, 1: with a path, 2: there was no memory, or the path took too long */
#ifndef PATH_STATE
#define PATH_STATE ((d)->thorough < 0 ? 2 : (d)->thorough != 0)
#define PATH_WAS (before((d)->thorough) < 0 ? 2 : before((d)->thorough) != 0)
/* The same for writes() */
#define ON_PATH(d) ((d)->thorough > 0)
#define STILL_GOOD(d) ((d)->thorough >= 0)
#else
#define PATH_WAS PATH_STATE
#define ON_PATH(d) (PATH_STATE == 1)
#define STILL_GOOD(d) (PATH_STATE != 2)
#endif
#define IN_STATE(d) (PATH_STATE == ((d)->thorough < 0 ? 2 : (d)->thorough != 0))
/* A path or the usual search can go on from here, or the next call says that it can't. */
#define GOES_ON(d) ((d)->thorough < 0 || ((d)->thorough ? WAITING(d) : READY(d) && FITS(d) && ROWS_RIGHT(d)))
#define FITS(d) ((d)->block.literal_count <= LITERAL_ROOM && (d)->block.count <= SEQUENCES + MORE_SEQUENCES && \
	(d)->block.run <= (d)->block.literal_count && (d)->block.counted <= (d)->block.literal_count && \
	(d)->block.listed <= (d)->block.count && FROM_START(d) && FLUSHED(&(d)->block.bits) && \
	SEQUENCES_MARKED((d)->block.list, (d)->block.count) && UNMARKED(d) && USES_KNOWN(&(d)->block, (d)->block.listed) && FOLLOWED(d) && UNMOVED(d))

#define NOTHING_YET(d) ((d)->at == BEGIN && (d)->block.literal_count == 0 && (d)->block.count == 0 && (d)->block.run == 0)

/* Returns NULL if there is no memory. */
Deflater *deflate_new(void)
PROMISE(
	needs(1)
	writes(heap)
	gives(returned == NULL || object(returned, sizeof(Deflater)))
	gives(returned == NULL || BUFFERS(returned))
	gives(returned == NULL || missing(returned->paths))
);
void deflate_free(Deflater *d)
PROMISE(
	needs(d == NULL || object(d, sizeof(Deflater)))
	needs(d == NULL || (OWNED(d->window) && OWNED(d->tables) && OWNED(d->found)))
	needs(d == NULL || (OWNED(d->block.literals) && OWNED(d->block.list) && OWNED(d->block.bits.packed)))
	needs(d == NULL || (d->paths ? object(d->paths, sizeof(Paths)) : missing(d->paths)))
	needs(d == NULL || d->paths == NULL || (OWNED(d->paths->steps) && OWNED(d->paths->options) && OWNED(d->paths->counts)))
	needs(d == NULL || d->paths == NULL || (OWNED(d->paths->best) && OWNED(d->paths->seen) && OWNED(d->paths->before)))
	writes(heap)
	frees(d != NULL: d, d->window, d->tables, d->found, d->block.literals, d->block.list, d->block.bits.packed)
	frees(d != NULL && d->paths != NULL: d->paths, d->paths->steps, d->paths->options, d->paths->counts, d->paths->best, d->paths->seen, d->paths->before)
);

/* Begin with new data. It has rows of this many bytes, which are one byte and
 * then pixels of `unit` bytes. The CRC goes on from there. */
void deflate_start(Deflater *d, size_t row, int unit, uint32_t crc, Output *out)
PROMISE(
	needs(object(d, sizeof(Deflater)) && BUFFERS(d) && object(out, sizeof(Output)))
	needs(unit >= 1 && unit <= 4 && row > (size_t) unit && row <= DEFLATE_ROOM)
	writes(NEW_START(d))
	gives(points(d->block.bits.to, out))
	gives(READY(d) && FITS(d) && NOTHING_YET(d) && d->row == row && d->unit == unit)
	gives(ROWS_RIGHT(d) && AT_START(d) && d->up == d->row && d->first_end <= WINDOW && !d->repeated && d->oldest == BEGIN)
);

/* Right after the start. This does little for photos after a filter. */
void deflate_patiently(Deflater *d, enum Patience patience)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->patient));
/* Right after the start, for `all` bytes, which are all PLAIN: find the cheapest path of literals and matches, as far as that doesn't take too long.
 * Returns 0 if there is no memory. If the first bytes already take too long, nothing is written, and pushing them returns 0. */
int deflate_thoroughly(Deflater *d, size_t all)
PROMISE(
	needs(object(d, sizeof(Deflater)) && missing(d->paths))
	writes(pointer(d->paths), d->patient, d->thorough, d->all, d->done, d->searched, heap)
	gives(!returned || (PATHS_THERE(d) && d->thorough == 1 && d->patient))
	gives(returned || missing(d->paths))
);
/* Right after the start: look at fewer places for matches, and in photos, only at some rows. */
void deflate_quickly(Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater)) && object(d->tables, sizeof(Tables))) writes(d->quick, d->tables->compared));

/* Right after the start: only measure (SIZE_MAX), or write a single block
 * if it has at most this many bytes. Zero always writes. */
void deflate_measure(Deflater *d, size_t limit)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->block.bits.measures));
/* After deflate_measure() with SIZE_MAX: stop as soon as it is certain that there will be more than
 * `most` bytes, without the few around them. The function that notices it returns 0. This is only right
 * without PATIENT, which can divide a block into several ones with better codes. */
void deflate_give_up(Deflater *d, size_t most)
PROMISE(needs(object(d, sizeof(Deflater))) writes(d->block.bits.left) gives(!d->block.bits.left || (d->block.bits.left - 1) / 8 == most));
int deflate_written(const Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater))) writes());
/* The bytes, without the few around them */
size_t deflate_measured(const Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater))) writes());

/* Where the next n bytes belong. Write them there, and then call
 * deflate_push(). It returns 0 if there is no memory. The first bytes have to be at least one pixel,
 * and filtered ones whole rows. Proof: cases PATH_STATE; z3 */
uint8_t *deflate_room(Deflater *d, size_t n)
PROMISE(
	needs(PATH_STATE != 2)
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND) && IN_STATE(d) && n <= DEFLATE_ROOM && NEXT_PLACES(d, n))
	needs(PATH_STATE != 0 || (READY(d) && LIST_THERE(d) && FOLLOWED(d) && UNMOVED(d) && ROWS_RIGHT(d)))
	needs(PATH_STATE != 1 || (object(d->tables, sizeof(Tables)) && object(d->found, 4 * FOUND) && WRITER(d) && PATHS_THERE(d) && WAITING(d)))
	writes(d->filled, d->at, d->row_at, d->oldest, d->block_at, whole(d->window) ALSO_BASE(d))
	writes(ON_PATH(d): NEW_ROWS(d), NEW_WALK(d))
	gives(d->filled <= WINDOW - n && NEXT_PLACES(d, n))
	gives(PATH_WAS == 1 || (READY(d) && FOLLOWED(d) && UNMOVED(d) && ROWS_RIGHT(d)))
	gives(PATH_WAS != 1 || GOES_ON(d))
	gives(d->filled - d->oldest == before(d->filled) - before(d->oldest) || d->filled - d->oldest >= DEFLATE_ROOM)
	gives(FROM_BEFORE(d))
	gives(points(returned, d->window + d->filled))
);
/* Proof: cases PATH_STATE:3; z3 */
int deflate_push(Deflater *d, size_t n, enum Rows kind)
PROMISE(
	needs(object(d, sizeof(Deflater)) && IN_STATE(d) && n >= 1 && n <= DEFLATE_ROOM)
	needs(PATH_STATE == 2 || (DEFLATER(d) && WRITER(d) && d->filled + n <= WINDOW && NEXT_BYTES(d, n)))
	needs(PATH_STATE != 0 || (READY(d) && ROWS_RIGHT(d) && n >= (size_t) d->unit && (kind == PLAIN || n >= d->row)))
	needs(PATH_STATE != 1 || (PATHS_THERE(d) && WAITING(d) && n >= d->row))
	writes(STILL_GOOD(d): NEW_ROWS(d))
	writes(ON_PATH(d): NEW_WALK(d))
	gives(PATH_WAS != 2 || !returned)
	gives(PATH_WAS == 2 || !returned || (GOES_ON(d) && d->thorough >= 0 && (d->thorough == 0 || PATH_WAS == 1)))
	gives(PATH_WAS == 2 || !returned || n < d->row || d->filled - d->oldest >= d->row)
);

/* Add a row that has only this byte and then zeros, because its pixels are the
 * same as in the row before, which has to be there. Returns 0 if there is no memory.
 * Proof: cases PATH_STATE; z3 */
int deflate_same_row(Deflater *d, uint8_t first)
PROMISE(
	needs(PATH_STATE != 2)
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && IN_STATE(d) && d->filled - d->oldest >= d->row && NEXT_IS_SAME(d, first))
	needs(PATH_STATE != 0 || (READY(d) && ROWS_RIGHT(d)))
	needs(PATH_STATE != 1 || (PATHS_THERE(d) && WAITING(d)))
	writes(d->filled, d->at, d->row_at, d->oldest, d->up, d->adler, NEW_BLOCK(d), whole(d->window) ALSO_BASE(d))
	writes(ON_PATH(d): NEW_ROWS(d), NEW_WALK(d))
	gives(!returned || (GOES_ON(d) && d->thorough >= 0 && (d->thorough == 0 || PATH_WAS == 1) && d->filled - d->oldest >= d->row))
);

/* Write the rest. Returns 0 if there is no memory. Proof: cases PATH_STATE; z3 */
int deflate_end(Deflater *d)
PROMISE(
	needs(PATH_STATE != 2)
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && OPEN_WRITER(d) && IN_STATE(d))
	needs(PATH_STATE != 0 || READY(d))
	needs(PATH_STATE != 1 || (PATHS_THERE(d) && WAITING(d)))
	writes(NEW_BLOCK(d))
	writes(ON_PATH(d): NEW_ROWS(d), NEW_WALK(d))
	gives(!returned || (FLUSHED(&d->block.bits) && ALL_WRITTEN(d)))
);

/* For all data at once, instead of deflate_room(), deflate_push() and deflate_end(), if there
 * are at most SMALL_ROOM bytes. This takes longer, but looks for the smallest result. Write
 * the data to the first one, and then call the second one. It returns 0 if there is no
 * memory. After deflate_measure(), it writes all blocks if they have at most that many bytes. */
enum { SMALL_ROOM = 66000 };
uint8_t *deflate_small_room(Deflater *d)
PROMISE(
	needs(object(d, sizeof(Deflater)) && object(d->window, WINDOW + BEHIND))
	writes()
	gives(points(returned, d->window + BEGIN))
);
int deflate_small(Deflater *d, size_t n)
PROMISE(
	needs(object(d, sizeof(Deflater)) && DEFLATER(d) && WRITER(d) && READY(d) && n >= 1 && n <= SMALL_ROOM)
	needs(NOTHING_YET(d) && AT_START(d) && NEXT_BYTES(d, n))
	writes(d->filled, d->at, d->row_at, d->patient, d->adler, d->costs, NEW_BLOCK(d), whole(d->window))
	gives(!returned || (d->at == BEGIN + n && ALL_WRITTEN(d)))
);

/* The CRC of what was written */
uint32_t deflate_crc(const Deflater *d)
PROMISE(needs(object(d, sizeof(Deflater))) writes());
