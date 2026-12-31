/* For any block in a chunk, distinguish listed levels from those
 * that receive their own token. Only a block with such a level gets
 * an extra entry before the band. */
#pragma once

anything(any_list_block);
#define LIST_BLOCK (any_list_block & (CHUNK - 1))
#define LIST_LEVELS(m, band, j) ((m)[j] & (band))
#define LIST_NEW(m, other, band, j) (LIST_LEVELS(m, band, j) & ~(other)[j])
#define LIST_END(m, other, band, front, j) (LIST_NEW(m, other, band, j) ? (front) : (uint64_t) 0)
#define LIST_MASKS(l, m, other, band, front, j) ( \
	(l)->mask[j] == (LIST_LEVELS(m, band, j) | LIST_END(m, other, band, front, j)) && \
	(l)->own_mask[j] == (LIST_NEW(m, other, band, j) | LIST_END(m, other, band, front, j)))
#define LIST_FLAGS(m, other, band, some, full, j) ( \
	(((some) >> (j)) & 1) == (LIST_NEW(m, other, band, j) != 0) && \
	(((full) >> (j)) & 1) == (LIST_NEW(m, other, band, j) >> 63))

#ifdef VALUES
#define LIST_GIVES(...) gives(__VA_ARGS__)
#else
#define LIST_GIVES(...)
#endif

/* Each byte of a mask names a group of eight levels. Exactly
 * the nonempty groups are appended, in square then byte order. */
anything(any_written_group);
#define WRITTEN_GROUP (any_written_group & (GROUPS - 1))
#define GROUP_OFFSET(square) ((uint64_t) (square) * 0x0808080808080808ULL)
#define GROUP_NONEMPTY(mask, byte) (((mask) >> (8 * (byte)) & 255) != 0)

#define add_ones(to_, bits_, more_) ({ \
	uint8_t *const out_ = (to_); \
	const unsigned active_ = (bits_); \
	const uint8_t was_ = l->group[WRITTEN_GROUP]; \
	__CPROVER_assert(inspected < n && out_ == l->group + reserved && \
		(active_ >> GROUP_BIT & 1) == GROUP_NONEMPTY(l->mask[inspected], GROUP_BIT), \
		"each mask byte supplies just its nonempty groups in square order"); \
	__CPROVER_assert((more_) == GROUP_OFFSET(inspected) && GROUP_RANGE(more_), \
		"the first group of each square has the correct byte offset"); \
	const int added_ = add_ones(out_, active_, more_); \
	__CPROVER_assert(!(active_ >> GROUP_BIT & 1) || (GROUP_RANK(active_, GROUP_BIT) < added_ && \
		out_[GROUP_RANK(active_, GROUP_BIT)] == 8 * inspected + GROUP_BIT), \
		"the set bit identifies the full group number including the last square"); \
	__CPROVER_assert(WRITTEN_GROUP >= reserved || l->group[WRITTEN_GROUP] == was_, "later groups preserve the earlier list"); \
	inspected++; \
	reserved += added_; \
	added_; \
})
