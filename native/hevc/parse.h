/* Reads the trees of blocks of a slice */
#pragma once
#include "state.h"

/* Begins with the data at `at` in the unit of the slice. */
void hevc_start_data(Lane *l, uint32_t at);
/* Continues with the next part of the data. */
void hevc_next_data(Lane *l);
/* Sets the states to those at the beginning of a slice. */
void hevc_first_states_of(Lane *l);
/* Which neighbours of the current tree belong to the same slice and tile */
int hevc_neighbours(const Lane *l);
/* Reads the current tree. Returns 0 if the data is damaged. The tree has the
 * blocks before that place then. */
int hevc_read_tree(Lane *l, Tree *t, const Notes *n, int around);
/* Reads whether this is the end of the data. */
int hevc_is_end(Lane *l);
