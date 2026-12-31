/* A chunk has one list, an optional join, and, for refinement only,
 * an optional trailing run with correction bits. Observe the calls
 * separately from the writer's choice of the room and word count. */
#pragma once

typedef struct {
	int words, joined, pending, ready;
} TokenBatch;

#define START_BATCH(others_) \
	*batch = (TokenBatch) { 0 }; \
	const uint64_t *const other_masks = (others_); \
	int phase = 0

#define CHECK_LIST(list_, levels_, masks_, count_, run_) \
	__CPROVER_assert(phase == 0 && (list_) == l && (count_) == n && (run_) == &s->run && \
		(levels_) == b->levels + SQUARE * from && (masks_) == b->masks[p->low] + from, \
		"list every block of this chunk at the requested bit position")

#define list_low_levels(list_, levels_, masks_, count_, run_) do { \
	CHECK_LIST(list_, levels_, masks_, count_, run_); \
	__CPROVER_assert(p->type == FIRST && p->to == SIDE, "compact places are only for the short initial band"); \
	list_low_levels(list_, levels_, masks_, count_, run_); \
	batch->pending = s->run; \
	phase = 1; \
} while (0)

#define list_levels(list_, levels_, masks_, others_, count_, begin_, run_) do { \
	CHECK_LIST(list_, levels_, masks_, count_, run_); \
	__CPROVER_assert((p->type == LAST || p->to != SIDE) && (others_) == other_masks && (begin_) == p->from, \
		"full places use the band start and just the previously coded levels"); \
	list_levels(list_, levels_, masks_, others_, count_, begin_, run_); \
	batch->pending = s->run; \
	phase = 1; \
} while (0)

#define first_kinds(list_, low_, front_) ({ \
	__CPROVER_assert(phase == 1 && (list_) == l && (low_) == p->low && \
		(front_) == (p->from == 1 ? 255 : p->from - 1), "initial kinds use the listed band and its end marker"); \
	const int odd_ = first_kinds(list_, low_, front_); \
	batch->joined = odd_ != 0; \
	phase = 2; \
	odd_; \
})

#define first_ends(list_) ({ \
	__CPROVER_assert(phase == 2 && (list_) == l, "initial ends amend the kinds before a join"); \
	const int more_ = first_ends(list_); \
	batch->joined |= more_ != 0; \
	batch->words = l->count; \
	batch->ready = !batch->joined; \
	phase = 3; \
	more_; \
})

#define first_join(...) BATCH_INITIAL(__VA_ARGS__)
#define BATCH_INITIAL(list_, blocks_, index_, plan_, out_, length_) ({ \
	__CPROVER_assert(phase == 3 && batch->joined && (list_) == l && (blocks_) == b && (index_) == from && \
		(plan_) == p && (out_) == room, "only an exceptional initial list goes to the room for this chunk"); \
	const int size_ = first_join(list_, blocks_, index_, plan_, out_, length_); \
	batch->words = *(length_); \
	batch->ready = 1; \
	phase = 4; \
	size_; \
})

#define BATCH_OWN(list_, low_) ({ \
	__CPROVER_assert(phase == 1 && (list_) == l && (low_) == p->low, "select signs and corrections from the listed bit"); \
	const int gap_ = list_own(list_, low_); \
	separate_gaps = gap_ != 0; \
	phase = 2; \
	gap_; \
})

#define BATCH_KINDS(list_) ({ \
	__CPROVER_assert(phase == 2 && (list_) == l, "refinement kinds follow the selection of new signs"); \
	const int odd_ = last_kinds(list_); \
	batch->joined = separate_gaps || odd_; \
	phase = 3; \
	odd_; \
})

#define BATCH_GAPS(list_) do { \
	__CPROVER_assert(phase == 3 && separate_gaps && (list_) == l, "only long gaps add marks after the refinement kinds"); \
	mark_gaps(list_); \
	phase = 4; \
} while (0)

#define BATCH_ENDS(list_) ({ \
	__CPROVER_assert(phase == 3 + separate_gaps && (list_) == l, "apply refinement ends after all gap marks"); \
	const int more_ = last_ends(list_); \
	batch->joined |= more_ != 0; \
	batch->words = l->own_count; \
	flush = l->count > 0 && !(l->is_own[(l->count - 1) >> 4] & (1u << ((l->count - 1) & 15))); \
	batch->ready = !batch->joined && !flush; \
	phase = 5 + !batch->joined; \
	more_; \
})

#define BATCH_JOIN(list_, out_) ({ \
	__CPROVER_assert(phase == 5 && batch->joined && (list_) == l && (out_) == room, \
		"only an exceptional refinement list goes to the room for this chunk"); \
	const int size_ = last_join(list_, out_); \
	batch->words = size_; \
	batch->ready = !flush; \
	phase = 6; \
	size_; \
})

#define BATCH_ENTRY(list_, rank_, group_, base_) ({ \
	__CPROVER_assert(phase == 6 && flush && (list_) == l && (rank_) == l->own_count - 1 && \
		*(group_) == 0 && *(base_) == 0, "find the last sign or end starting at the first entry"); \
	const int entry_ = entry_with(list_, rank_, group_, base_); \
	corrections = entry_ + 1; \
	phase = 7; \
	entry_; \
})

#define BATCH_BITS(out_, list_, begin_, stop_) ({ \
	__CPROVER_assert(phase == 6 + (l->own_count > 0) && flush && (out_) == rest + 1 && (list_) == l && \
		(begin_) == corrections && (stop_) == l->count, "append all corrections after the final sign or end"); \
	__CPROVER_assert(!batch->pending || END_RUN_SAYS(rest[0], 23, batch->pending), \
		"a nonempty trailing run gives its full count before the corrections"); \
	const int size_ = put_last_bits(out_, list_, begin_, stop_); \
	phase = 8; \
	size_; \
})

#define BATCH_COPY(out_, in_, size_) do { \
	const int extra_ = 1 + LAST_BITS(corrections, l->count); \
	__CPROVER_assert(phase == 8 && (out_) == (batch->joined ? room : l->tokens) + batch->words && \
		(in_) == rest && (size_) == sizeof(uint32_t) * extra_, "the trailing run extends the chosen buffer exactly once"); \
	memcpy(out_, in_, size_); \
	batch->words += extra_; \
	batch->pending = 0; \
	batch->ready = 1; \
	phase = 9; \
} while (0)
