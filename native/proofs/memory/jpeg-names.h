/* Follow one weighted symbol from the original list, through
 * every insertion, to the symbol bytes of the JPEG header. */
#pragma once

anything(any_named_row);
#define NAMED_ROW(n) (1 + (any_named_row & 255) % (n))
#define NAMES_TRACK(track, n, where) \
	needs((track) >= 1 && (track) <= (n) && object(where, sizeof(*(where))))
#define NAME_RETAINED(list, track, i, at, value) ((list)[(track) < (at) || (track) > (i) ? (track) : (track) + 1] == (value))
#define NAME_PLACE(track, i, at) ((track) == (i) ? (at) : \
	(track) >= (at) && (track) < (i) ? (track) + 1 : (track))
#define NAME_SAYS(list, track, i, where) ((where) >= 1 && (where) <= 256 && \
	((track) > (i) ? (where) == (track) : (where) <= (i)) && (list)[where] == before((list)[track]))
#define NAME_BYTE(c, n, place, value) ((c)->symbol[(n) - (place)] == (uint8_t) (value))
