/* Connect the three passes over a full band. The run after the
 * chunk starts at the last occupied square if it has a tail, and
 * one square later if its own levels reach the last coefficient. */
#pragma once

#define find_groups(list_, masks_, other_, n_, band_, front_, out_) ({ \
	__CPROVER_assert(found < 0 && (list_) == l && (masks_) == masks && (other_) == others && (n_) == n && (out_) == &k, \
		"the full list finds both masks for every square of this chunk"); \
	__CPROVER_assert((band_) == ~(((uint64_t) 1 << from) - 1) && (front_) == ((uint64_t) 1 << from) / 2, \
		"the band runs to the last level with one place just before it"); \
	found = find_groups(list_, masks_, other_, n_, band_, front_, out_); \
	seen = k; \
	found; \
})

#define list_groups(list_, levels_, groups_) do { \
	const int quantity_ = (groups_); \
	__CPROVER_assert(!placed && found >= 0 && quantity_ == found && (list_) == l && (levels_) == levels, \
		"append precisely the groups that were found to the same list"); \
	list_groups(list_, levels_, quantity_); \
	placed = 1; \
} while (0)

#define note_ends(list_, kinds_, run_) do { \
	__CPROVER_assert(placed && !noted && (list_) == l && (kinds_).some == seen.some && \
		(kinds_).full == seen.full && seen.some && (run_) == prior, \
		"pending ends start at the incoming run and use both original flags"); \
	note_ends(list_, kinds_, run_); \
	noted = 1; \
} while (0)

#define LAST_OCCUPIED(kinds, j, size) ((j) >= 0 && (j) < (size) && ((kinds).some >> ((j) & 31)) == 1)
