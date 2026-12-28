/* What the list of a block stands for, for the proofs of ../../deflate.c.
 *
 * DATA(k) is byte k of everything that is compressed: all rows, one behind the other. It can be anything, but never changes.
 * The window has a part of it, and this moves. Each sequence of the list knows where it begins in the data, and where its literals
 * are. These two numbers only exist here.
 *
 * All facts are about one sequence and one byte of the data, any_sequence and any_byte, which can be any, and
 * sometimes about a later sequence. If each sequence begins
 * where the one before it ends, each literal is the byte at its place, and each byte of a match is the one that is `distance` before
 * it, then a reader that goes through the list gets the data. */
#pragma once

anything(any_byte);
anything(any_later);
extern const uint8_t all_data[__CPROVER_constant_infinity_uint];
#define DATA(k) all_data[k]
/* All places are far below this, so sums of them fit. */
#define LAST_PLACE (1u << 30)

/* The distance of a match in the list */
#define DISTANCE_OF(s) ((s).distance >= 4 && (s).distance < DISTANCES ? \
	((2u + ((s).distance & 1)) << EXTRA_BITS((s).distance)) + ((s).more >> (32 - EXTRA_BITS((s).distance))) + 1 : (s).distance + 1u)

/* Where the match of a sequence begins and ends */
#define COPY_FROM(s) ((s).place + (s).literals)
#define COPY_END(s) (COPY_FROM(s) + SHORTEST + (s).length)
#define IS_WITHIN(k, from, to) ((size_t) (k) >= (from) && (size_t) (k) < (to))
/* The bytes of the data from one place to another are those at this distance. */
#define REPEATS(from, to, distance) whichever(any_byte, (int) LAST_PLACE, !IS_WITHIN(any_byte, from, to) || \
	((size_t) any_byte >= (distance) && DATA(any_byte) == DATA((size_t) any_byte - (distance))))
/* Its numbers are small enough. */
#define HAS_PLACE(s) ((s).place <= LAST_PLACE && COPY_END(s) <= LAST_PLACE && (s).literal <= LITERAL_ROOM - (s).literals)
/* A sequence ends here, and the next one begins. */
#define JOINS(s, to, to_literal) (COPY_END(s) == (to) && (s).literal + (s).literals == (to_literal))
/* The sequences of a list from number `from` to n stand for the data from their first place to `end`. */
#define NEXT_PLACE(list, i, n, end) ((i) + 1 < (n) ? (list)[(i) + 1].place : (end))
#define NEXT_LITERAL(list, i, n, end) ((i) + 1 < (n) ? (list)[(i) + 1].literal : (end))
#define COPIES_LISTED(list, from, n, end, end_literal) whichever(any_sequence, n, (size_t) any_sequence < (from) || \
	(JOINS((list)[any_sequence], NEXT_PLACE(list, (size_t) any_sequence, n, end), NEXT_LITERAL(list, (size_t) any_sequence, n, end_literal)) && \
	HAS_PLACE((list)[any_sequence]) && \
	REPEATS(COPY_FROM((list)[any_sequence]), COPY_END((list)[any_sequence]), DISTANCE_OF((list)[any_sequence]))))
/* The first n sequences are the same ones, at the same places. */
#define PLACES_STAY(list, n, old) (whichever(any_sequence, n, (list)[any_sequence].place == old((list)[any_sequence].place) && \
	(list)[any_sequence].literal == old((list)[any_sequence].literal) && (list)[any_sequence].literals == old((list)[any_sequence].literals) && \
	(list)[any_sequence].length == old((list)[any_sequence].length)) && \
	whichever(any_sequence, (int) (n) - 1, (list)[(size_t) any_sequence + 1].place == old((list)[(size_t) any_sequence + 1].place) && (list)[(size_t) any_sequence + 1].literal == old((list)[(size_t) any_sequence + 1].literal) && \
	(list)[(size_t) any_sequence + 1].literals == old((list)[(size_t) any_sequence + 1].literals) && (list)[(size_t) any_sequence + 1].more == old((list)[(size_t) any_sequence + 1].more)) && \
	whichever(any_later, n, (list)[any_later].literal == old((list)[any_later].literal)))
/* These literals are bytes of the data, from `place` on. */
#define LITERALS_ARE(texts, first, n, place) whichever(any_byte, (int) LAST_PLACE, !IS_WITHIN(any_byte, place, (place) + (n)) || \
	(texts)[(first) + ((size_t) any_byte - (place))] == DATA(any_byte))
/* Each sequence begins where the one before it ends, */
#define TILED(list, n, end, end_literal) whichever(any_sequence, n, HAS_PLACE((list)[any_sequence]) && \
	JOINS((list)[any_sequence], NEXT_PLACE(list, (size_t) any_sequence, n, end), NEXT_LITERAL(list, (size_t) any_sequence, n, end_literal)))
/* its literals are before those of any later one, */
#define IN_ORDER_UP_TO(list, n, to_literal) whichever(any_sequence, n, (list)[any_sequence].literal + (list)[any_sequence].literals <= (to_literal))
#define ORDERED(list, n, end_literal) (IN_ORDER_UP_TO(list, n, end_literal) && whichever(any_later, n, IN_ORDER_UP_TO(list, any_later, (list)[any_later].literal)))
/* and stands for the data there. */
#define LISTED_RIGHT(list, texts, n, end, end_literal) (ALL_LISTED(list, texts, n, end, end_literal) && ENDS_RIGHT(list, n, 1))
#define ALL_LISTED(list, texts, n, end, end_literal) (COPIES_LISTED(list, 0, n, end, end_literal) && ORDERED(list, n, end_literal) && \
	whichever(any_sequence, n, LITERALS_ARE(texts, (list)[any_sequence].literal, (list)[any_sequence].literals, (list)[any_sequence].place)))
/* All of a list, with a run of literals at its end: it begins at `start` in the data, and has everything up to `end`. */
#define STANDS_FOR(list, texts, n, run, literal_count, start, end) (LISTED_RIGHT(list, texts, n, (end) - (run), (literal_count) - (run)) && \
	(run) <= (end) && LITERALS_ARE(texts, (literal_count) - (run), run, (end) - (run)) && \
	((n) ? (list)[0].place : (end) - (run)) == (start) && ((n) ? (list)[0].literal : (literal_count) - (run)) == 0)

/* The window from one place to another has the data from `base` + this place on. */
anything(any_place);
#define WINDOW_IS(window, base, from, to) (DATA_PLACE((base) + (from)) && whichever(any_place, (int) (to), (size_t) any_place < (from) || (window)[any_place] == DATA((base) + any_place)))
#define DATA_PLACE(k) ((k) <= 1 << 29)
/* The first n bytes at two places in memory are the same. For the data, they are those from `place` on. */
#define SAME_FROM(to, from, n, place) whichever(any_byte, (int) LAST_PLACE, !IS_WITHIN(any_byte, place, (place) + (n)) || \
	(to)[(size_t) any_byte - (place)] == (from)[(size_t) any_byte - (place)])
/* and so is the very first one. */
#define FIRST_STAYS(list, n, old) ((n) == 0 || ((list)[0].place == old((list)[0].place) && (list)[0].literal == old((list)[0].literal) && (list)[0].more == old((list)[0].more)))
/* Only the first of the new sequences has literals. */
#define NEW_LITERALS(list, from, n, first, count) (NEW_LITERAL(any_sequence, list, from, n, first, count) && NEW_LITERAL(any_later, list, from, n, first, count))
#define NEW_LITERAL(i, list, from, n, first, count) whichever(i, n, (size_t) i < (from) || \
	((list)[i].literals == ((size_t) i == (from) ? (count) : 0) && (list)[i].literal == (first) + ((size_t) i == (from) ? 0 : (count))))

/* ---- Ends that have moved ----
 *
 * A match can take bytes from the end of the one before it, and has a mark then: how many. Until the block is written, they can go
 * back. So both distances have to be right for these bytes, and the length that the match had before is always the same:
 * its length without the mark, but with the bytes that the next one took. The moves went from the last match to the first, so
 * taking them back from the first to the last is always possible. If they stay (`back` is 0), nobody needs that length. */
#define MARK(s) ((s).more & 255u)
#define NEXT_MARK(list, i, n) ((i) + 1 < (n) ? MARK((list)[(i) + 1]) : 0u)
#define LENGTH_BEFORE(list, i, n) ((list)[i].length + NEXT_MARK(list, i, n) - MARK((list)[i]))
#define ENDS_RIGHT(list, n, back) (((n) == 0 || MARK((list)[0]) == 0) && whichever(any_sequence, n, \
	MARK((list)[any_sequence]) <= (list)[any_sequence].length && (MARK((list)[any_sequence]) == 0 || (list)[any_sequence].literals == 0) && (!(back) || LENGTH_BEFORE(list, (size_t) any_sequence, n) <= 255) && \
	((size_t) any_sequence + 1 >= (n) || MARK((list)[(size_t) any_sequence + 1]) == 0 || ((list)[(size_t) any_sequence + 1].literals == 0 && \
	REPEATS((list)[(size_t) any_sequence + 1].place, (list)[(size_t) any_sequence + 1].place + MARK((list)[(size_t) any_sequence + 1]), DISTANCE_OF((list)[any_sequence]))))))
/* These have no mark. */
#define NO_MARKS(list, from, n) whichever(any_sequence, n, (size_t) any_sequence < (from) || MARK((list)[any_sequence]) == 0)
/* The same for the one behind each of them, */
#define NEXT_UNMARKED(list, from, n) whichever(any_sequence, n, (size_t) any_sequence < (from) || (size_t) any_sequence + 1 >= (n) || MARK((list)[(size_t) any_sequence + 1]) == 0)
/* and for the first one as well */
#define NEW_UNMARKED(list, from, n) (((from) >= (n) || MARK((list)[from]) == 0) && NEXT_UNMARKED(list, from, n))
