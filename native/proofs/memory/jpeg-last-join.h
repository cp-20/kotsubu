/* Observe the calls in last_join. Keep separate cursors for the
 * input tokens and the output words. A plain interval goes to one
 * copy. A replacement is either a sign or an optional run followed
 * by the corrections since the preceding sign or end. */
#pragma once

#define next_odd(list_, start_, stop_) ({ \
	__CPROVER_assert((list_) == l && (start_) == consumed && (stop_) == l->own_count, \
		"each search starts after the last replaced token and stops at the number of slots"); \
	next_odd(list_, start_, stop_); \
})

#define memcpy(out_, in_, bytes_) do { \
	__CPROVER_assert((out_) == room + written && (in_) == l->tokens + consumed && \
		(bytes_) == (size_t) (until - consumed) * 4, "copy just the unchanged refinement tokens in their original order"); \
	memcpy(out_, in_, bytes_); \
	written += until - consumed; \
	consumed = until + (until < l->own_count); \
} while (0)

#define entry_with(list_, rank_, group_, base_) ({ \
	__CPROVER_assert((list_) == l && (rank_) == request && (group_) == &word && (base_) == &first, \
		"the two ranks select the previous and current entries in order"); \
	const int entry_ = entry_with(list_, rank_, group_, base_); \
	if (request == i) final_entry = entry_; else begin_entry = entry_ + 1; \
	request++; \
	entry_; \
})

#define put_new_level(...) JOIN_LEVEL(__VA_ARGS__)
#define JOIN_LEVEL(out_, list_, from_, to_, record_) ({ \
	__CPROVER_assert((out_) == room + written && (list_) == l && l->level[final_entry] && \
		(from_) == (begin_entry < final_entry ? begin_entry : final_entry) && (to_) == final_entry, \
		"the sign follows the copied prefix with just its own corrections"); \
	const int words_ = put_new_level(out_, list_, from_, to_, record_); \
	written += words_; \
	finished = 1; \
	words_; \
})

#define blocks_of(list_, rank_, cursor_) ({ \
	__CPROVER_assert((list_) == l && (rank_) == i && (cursor_) == &end && !l->level[final_entry], \
		"the pending blocks come from the current end slot"); \
	pending = blocks_of(list_, rank_, cursor_); \
	pending; \
})

#define put_last_bits(out_, list_, from_, to_) ({ \
	__CPROVER_assert(pending >= 0 && (!pending || END_RUN_SAYS(room[written], 23, pending)), \
		"a nonempty run gives its full count before the corrections"); \
	written += pending > 0; \
	__CPROVER_assert((out_) == room + written && (list_) == l && (from_) == begin_entry && (to_) == final_entry, \
		"the end takes the complete interval of unused correction bits"); \
	const int words_ = put_last_bits(out_, list_, from_, to_); \
	written += words_; \
	finished = 1; \
	words_; \
})
