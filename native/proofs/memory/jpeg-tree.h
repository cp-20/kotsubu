/* The two queues in find_depths. A watched entry can be a leaf
 * or a previous join. A join must point to a strictly later one.
 * The length row is chosen independently of the entry. */
#pragma once

anything(tree_queue);
anything(tree_item);
anything(tree_length);

#define TREE_Q (tree_queue & 1)
#define TREE_ITEM (tree_item & 511)
#define TREE_ROW (tree_length & 63)
#define TREE_FRONT(i) (next[0] == n || \
	(next[1] < (i) && joined[next[1]] < (list[next[0]] >> 8)))
#define TREE_TAKEN(i, j) (from == take && next[0] == leaves + !take && next[1] == pairs + take && \
	above[take][position] == (i) && sum == (j ? picked[0] + picked[1] : picked[0]))
#define TREE_PARENT(i) (TREE_ITEM < next[TREE_Q] ? \
	parent >= 0 && parent < (i) && (!TREE_Q || TREE_ITEM < parent) && above[TREE_Q][TREE_ITEM] == parent : parent == -1)
#define TREE_REACHED(i) (depth[n - 2] == 1 && (!TREE_Q || TREE_ITEM <= (i) || TREE_ITEM >= n - 2 || \
	depth[TREE_ITEM] == (uint8_t) (depth[parent] + 1)))
#define TREE_DEPTH(i) ((unsigned) depth[above[0][i]])
#define TREE_LENGTH(i) (TREE_DEPTH(i) > 63u ? 63u : TREE_DEPTH(i))
