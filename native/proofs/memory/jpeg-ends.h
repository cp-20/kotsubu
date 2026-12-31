/* Looking up an exceptional run. The low word is its token number.
 * Every record skipped on this call must have a smaller number. */
#pragma once

anything(any_end_record);
#define END_INDEX (any_end_record & 31)
#define END_BEFORE(l, index, number) ((int) ((l)->ends[index] & 0xffff) < (number))
#define END_PASSED(l, from, to, number) (END_INDEX < (from) || END_INDEX >= (to) || END_BEFORE(l, END_INDEX, number))
#define END_AT(l, k) ((l)->ends[(k) & 31])
#define END_BLOCKS(l, k, number) ((k) < (l)->end_count && (int) (END_AT(l, k) & 0xffff) == (number) ? END_AT(l, k) >> 16 : 1u)
