/* end_run hands the unfinished count to use_tokens only once.
 * The first token carries the high bits. With nine to fourteen
 * extra bits the rest is a raw word whose kind names its size. */
#pragma once

#define use_tokens(scan_, type_, list_, count_, goal_) ({ \
	const int sent_ = (count_); \
	const void *const list_sent_ = (list_); \
	__CPROVER_assert(pending > 0 && (type_) == p->type && (scan_) == s && (goal_) == g && !(scan_)->run, \
		"the unfinished run goes to the current scan and leaves no pending blocks"); \
	if ((type_) == LAST) { \
		const uint32_t current_ = *(const uint32_t *) list_sent_; \
		const uint32_t bits_ = current_ >> 27, tail_ = current_ & 0x7ffffff; \
		__CPROVER_assert(sent_ == 1 && bits_ < 15 && tail_ < (1u << bits_) && (1u << bits_) + tail_ == (uint32_t) pending, \
			"one final refinement token names the exact number of blocks"); \
	} else { \
		const uint16_t *const ends_ = list_sent_; \
		const uint32_t first_ = ends_[0], bits_ = first_ >> 12, more_ = bits_ > 8 ? bits_ - 8 : 0; \
		__CPROVER_assert(bits_ < 15 && sent_ == 1 + (more_ != 0) && (first_ & 0xf00) == 0, \
			"the first token of a final run gives its width and whether a raw token follows"); \
		const uint32_t second_ = sent_ == 2 ? ends_[1] : 0, rest_ = second_ & 255; \
		__CPROVER_assert(!more_ || (second_ >> 8 == 16 * more_ - 1 && rest_ < (1u << more_)), \
			"the raw word of a final run has exactly the low bits still missing"); \
		const uint32_t tail_ = ((first_ & 255) << more_) + rest_; \
		__CPROVER_assert(tail_ < (1u << bits_) && (1u << bits_) + tail_ == (uint32_t) pending, \
			"the two parts of a final run restore its original number of blocks"); \
	} \
	use_tokens(scan_, type_, list_sent_, sent_, goal_); \
})
