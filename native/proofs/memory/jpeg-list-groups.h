/* An arbitrary earlier entry and an arbitrary selected bit in
 * the group being appended. The byte position wraps every four
 * blocks. The offset into the source levels does not wrap. */
#pragma once
anything(any_group_entry);
anything(any_group_place);

#define GROUP_ENTRY (any_group_entry & (ENTRIES - 1))
#define GROUP_PLACE (any_group_place & 7)
#define GROUP_BEFORE(bits) __builtin_popcount((bits) & ((1u << GROUP_PLACE) - 1))
#define GROUP_SELECTED(bits) (((bits) >> GROUP_PLACE) & 1)
#define GROUP_STAYS(l, start, was, code) (GROUP_ENTRY >= (start) || \
	((l)->level[GROUP_ENTRY] == (was) && (l)->place[FRONT + GROUP_ENTRY] == (code)))
#define GROUP_MATCH(l, pos, levels, at) ((l)->level[pos] == (levels)[at] && \
	(l)->place[FRONT + (pos)] == (uint8_t) (at))
