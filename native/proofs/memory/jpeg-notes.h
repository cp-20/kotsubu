/* Each block with its own sign has an end in front of it.
 * A single pending block usually needs no record. The exceptions are
 * the initial run, and a block after an empty or full predecessor. */
#pragma once

anything(any_run_record);
#define NOTE_PICK (any_run_record & 31)
#define NOTE_FIRST(k) __builtin_ctz((k).some | (1u << 31))
#define NOTE_TOP(k, run) ((run) + NOTE_FIRST(k))
#define NOTE_INITIAL(l, k, run) (NOTE_TOP(k, run) == 1 || ((l)->end_count > 0 && (l)->ends[0] == (uint32_t) NOTE_TOP(k, run) << 16))
#define NOTE_BELOW(i) ((1u << ((i) & 31)) - 1)
#define NOTE_THROUGH(i) ((2u << ((i) & 31)) - 1)
#define NOTE_NEXT(k) (((k).some ^ (1u << NOTE_FIRST(k))) & (~((k).some << 1) | ((k).full << 1)))
#define NOTE_COUNT(k, run) ((NOTE_TOP(k, run) != 1) + __builtin_popcount(NOTE_NEXT(k)))
#define NOTE_FOLLOWS(k, i, prev) ((prev) >= 0 && (prev) < (i) && ((k).some >> ((prev) & 31) & 1) && \
	!((k).some & NOTE_BELOW(i) & ~NOTE_THROUGH(prev)))
#define NOTE_BLOCKS(k, i, prev) ((i) - (prev) - (int) (((k).full >> ((prev) & 31)) & 1))

#ifdef VALUES
#define NOTE_GIVES(...) gives(__VA_ARGS__)
#else
#define NOTE_GIVES(...)
#endif
