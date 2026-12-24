/* Preserve the VP8L bitstream while taking qsort, repeated linear searches
 * and memmoves out of the many small Huffman tables built for each icon.
 * The pinned encoder supplies RLE preprocessing and the canonical codes.
 */
#include "contracts.h"
#include "src/utils/huffman_encode_utils.h"

enum {
	/* Green values, prefixes of lengths, and the largest color cache */
	MOST_SYMBOLS = 256 + 24 + (1 << 10),
	/* So few leaves are sorted faster by inserting them. */
	FEW_LEAVES = 24,
};

/* The lengths of all codes fit into 4 bits. */
anything(any_symbol);
#define SHORT_CODES(lengths, symbols) whichever(any_symbol, symbols, (lengths)[any_symbol] <= 15)

/* What the proofs assume about these two functions of the library */
static void OptimizeHuffmanForRle(int length, uint8_t *good_for_rle, uint32_t *counts)
PROMISE(
	needs(object(good_for_rle, length) && object(counts, sizeof(*counts) * length) && length >= 1 && length <= MOST_SYMBOLS)
	writes(whole(good_for_rle), whole(counts))
);
static void ConvertBitDepthsToSymbols(HuffmanTreeCode *tree)
PROMISE(
	needs(object(tree, sizeof(*tree)) && object(tree->code_lengths, tree->num_symbols) && object(tree->codes, sizeof(uint16_t) * tree->num_symbols))
	needs(tree->num_symbols >= 1 && tree->num_symbols <= MOST_SYMBOLS && SHORT_CODES(tree->code_lengths, tree->num_symbols))
	writes(whole(tree->codes))
);

#define VP8LCreateHuffmanTree original_tree
#include "src/utils/huffman_encode_utils.c"
#undef VP8LCreateHuffmanTree

/* Move the leaf i in front of all with a larger count. */
static void
insert_leaf(HuffmanTree *a, int i)
PROMISE(
	needs(object(a, sizeof(*a) * ((size_t) i + 1)) && i >= 1 && i < FEW_LEAVES)
	writes(whole(a))
)
{
	const HuffmanTree item = a[i];
	while (i && a[i - 1].total_count > item.total_count)
	LOOP(
		writes(i, whole(a))
		keeps(i >= 0 && i <= entered(i))
		lessens(i)
	)
	{
		a[i] = a[i - 1];
		i--;
	}
	a[i] = item;
}

/* Copy the leaves in the order of one byte of their counts. */
static void
leaves_by_byte(const HuffmanTree *from, HuffmanTree *to, int n, unsigned shift)
PROMISE(
	needs(object(from, sizeof(*from) * n) && object(to, sizeof(*to) * n) && n >= 1 && n <= MOST_SYMBOLS && shift <= 24)
	writes(whole(to))
)
{
	unsigned places[256] = { 0 }, pos = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(places))
		places[(from[i].total_count >> shift) & 255]++;
	for (int i = 0; i < 256; i++)
	COUNTS(i, 256, pos, whole(places))
	{
		const unsigned size = places[i];
		places[i] = pos;
		pos += size;
	}
	for (int i = 0; i < n; i++)
	COUNTS(i, n, whole(to), whole(places))
	{
		const unsigned at = places[(from[i].total_count >> shift) & 255]++;
		/* This is always true, but a proof can't know it. */
		if (at < (unsigned) n)
			to[at] = from[i];
	}
}

/* Stable sort by ascending frequency. Input is already ordered by decreasing
 * symbol, the encoder's tie-break when removing the two lightest nodes.
 * Use the caller's spare tree space as scratch.
 */
static void
sort_leaves(HuffmanTree *a, int n, uint32_t max_count)
PROMISE(
	needs(object(a, sizeof(*a) * 2 * n) && n >= 2 && n <= MOST_SYMBOLS)
	writes(whole(a))
)
{
	if (n <= FEW_LEAVES) {
		for (int i = 1; i < n; i++)
		COUNTS(i, n, whole(a))
			insert_leaf(a, i);
		return;
	}
	/* The leaves are here, and the other half gets them in the order of the
	 * next byte. */
	int from = 0;
	for (unsigned shift = 0; max_count; shift += 8, max_count >>= 8)
	LOOP(
		writes(shift, max_count, from, whole(a))
		keeps((from == 0 || from == n) && shift % 8 == 0 && shift <= 32 && max_count <= (shift < 32 ? UINT32_MAX >> shift : 0))
		lessens(max_count)
	)
	{
		leaves_by_byte(a + from, a + (n - from), n, shift);
		from = n - from;
	}
	if (from)
		memcpy(a, a + n, n * sizeof(*a));
}

static int
take_min(const HuffmanTree *nodes, int n, int *leaf, int *parent, int end)
{
	if (*leaf < n && (*parent == end ||
			nodes[*leaf].total_count <= nodes[*parent].total_count))
		return (*leaf)++;
	return (*parent)++;
}

/* The nodes from `first` up to the last one have a parent, which isn't behind
 * the root. */
anything(any_node);
#define PARENTS(nodes, first, last, root) whichever(any_node, last, any_node < (first) || (unsigned) (nodes)[any_node].pool_index_left <= (unsigned) (root))

/* One more than the depth of the parent
 * Proof: choose */
static inline unsigned
depth_of(const HuffmanTree *nodes, int i, int root)
PROMISE(
	needs(object(nodes, sizeof(*nodes) * ((size_t) root + 1)) && root >= 2 && root < 2 * MOST_SYMBOLS && i >= 0 && i < root)
	needs(PARENTS(nodes, 0, root, root) && choose(any_node, i))
	writes()
)
{
	(void) root;                 /* only for the promise */
	return nodes[nodes[i].pool_index_left].pool_index_right + 1u;
}

/* Join n sorted leaves to a tree, and write the depth of each one, or its last
 * four bits. Returns the largest depth.
 *
 * The sum of the two lightest nodes is nondecreasing. Keep the sorted
 * leaves and the new parents in two FIFO queues. On a tie, the node that
 * was inserted first wins. Children precede parents in the same array,
 * so a reverse pass suffices to assign depths without recursion.
 */
static unsigned
join_leaves(HuffmanTree *nodes, int n, uint8_t *lengths, int symbols)
PROMISE(
	needs(object(nodes, sizeof(*nodes) * 2 * n) && object(lengths, symbols) && SHORT_CODES(lengths, symbols))
	needs(n >= 2 && n <= symbols && symbols <= MOST_SYMBOLS)
	writes(whole(nodes), whole(lengths))
	gives(SHORT_CODES(lengths, symbols))
)
{
	int leaf = 0, parent = n;
	const int root = 2 * n - 2;
	for (int next = n; next <= root; next++)
	LOOP(
		writes(next, leaf, parent, whole(nodes))
		keeps(next >= n && next <= root + 1 && leaf >= 0 && leaf <= n && parent >= n && parent <= next - (next > n) && leaf + parent == 2 * next - n &&
			PARENTS(nodes, 0, leaf, root) && PARENTS(nodes, n, parent, root))
		lessens(root + 1 - next)
	)
	{
		int a = take_min(nodes, n, &leaf, &parent, next);
		int b = take_min(nodes, n, &leaf, &parent, next);
		nodes[next].total_count = nodes[a].total_count + nodes[b].total_count;
		nodes[a].pool_index_left = nodes[b].pool_index_left = next;
	}
	nodes[root].pool_index_right = 0;
	for (int i = root - 1; i >= n; i--)
	LOOP(
		writes(i, whole(nodes))
		keeps(i >= n - 1 && i < root && PARENTS(nodes, 0, root, root))
		lessens(i)
	)
		nodes[i].pool_index_right = depth_of(nodes, i, root);
	unsigned deepest = 0;
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i, deepest, whole(lengths))
		keeps(i >= 0 && i <= n && SHORT_CODES(lengths, symbols))
		lessens(n - i)
	)
	{
		const unsigned depth = depth_of(nodes, i, root), symbol = nodes[i].value;
		if (depth > deepest)
			deepest = depth;
		/* This is always true, but a proof can't know it. */
		if (symbol < (unsigned) symbols)
			lengths[symbol] = depth & 15;
	}
	return deepest;
}

/* Make a leaf for each symbol that is used, from the last one to the first.
 * Its count is at least `floor`. The result is how many there are. */
static int
make_leaves(const uint32_t *counts, int symbols, uint32_t floor, HuffmanTree *nodes, uint32_t *largest)
PROMISE(
	needs(object(counts, sizeof(*counts) * symbols) && object(nodes, sizeof(*nodes) * symbols) && object(largest, sizeof(*largest)))
	needs(symbols >= 1 && symbols <= MOST_SYMBOLS)
	writes(whole(nodes), *largest)
	gives(returned >= 0 && returned <= symbols)
)
{
	int n = 0;
	*largest = 0;
	for (int i = symbols - 1; i >= 0; i--)
	LOOP(
		writes(i, n, *largest, whole(nodes))
		keeps(i >= -1 && i < symbols && n >= 0 && n < symbols - i)
		lessens(i + 1)
	)
		if (counts[i]) {
			const uint32_t count = counts[i] < floor ? floor : counts[i];
			nodes[n++] = (HuffmanTree) { count, i, 0, 0 };
			if (count > *largest)
				*largest = count;
		}
	return n;
}

static void
build_lengths(const uint32_t *counts, int symbols, HuffmanTree *nodes,
	int limit, uint8_t *lengths)
PROMISE(
	needs(object(counts, sizeof(*counts) * symbols) && object(nodes, sizeof(*nodes) * 3 * symbols) && object(lengths, symbols))
	needs(symbols >= 1 && symbols <= MOST_SYMBOLS && limit >= 1 && limit <= 15 && SHORT_CODES(lengths, symbols))
	writes(whole(nodes), whole(lengths))
	gives(SHORT_CODES(lengths, symbols))
)
{
	/* A tree with a larger floor is flatter. */
	for (int shift = 0; shift < 32; shift++)
	LOOP(
		writes(shift, whole(nodes), whole(lengths))
		keeps(shift >= 0 && shift <= 32 && SHORT_CODES(lengths, symbols))
		lessens(32 - shift)
	)
	{
		uint32_t largest;
		const int n = make_leaves(counts, symbols, 1u << shift, nodes, &largest);
		if (!n)
			return;
		if (n == 1) {
			const unsigned symbol = nodes[0].value;
			if (symbol < (unsigned) symbols)
				lengths[symbol] = 1;
			return;
		}
		sort_leaves(nodes, n, largest);
		if (join_leaves(nodes, n, lengths, symbols) <= (unsigned) limit)
			return;
	}
}

void
VP8LCreateHuffmanTree(uint32_t *counts, int limit, uint8_t *work,
	HuffmanTree *nodes, HuffmanTreeCode *code)
PROMISE(
	needs(object(code, sizeof(*code)) && object(code->code_lengths, code->num_symbols) && object(code->codes, sizeof(uint16_t) * code->num_symbols))
	needs(object(counts, sizeof(*counts) * code->num_symbols) && object(work, code->num_symbols) && object(nodes, sizeof(*nodes) * 3 * code->num_symbols))
	needs(code->num_symbols >= 1 && code->num_symbols <= MOST_SYMBOLS && limit >= 1 && limit <= 15)
	needs(SHORT_CODES(code->code_lengths, code->num_symbols))
	writes(whole(counts), whole(work), whole(nodes), whole(code->codes), whole(code->code_lengths))
)
{
	memset(work, 0, code->num_symbols);
	OptimizeHuffmanForRle(code->num_symbols, work, counts);
	build_lengths(counts, code->num_symbols, nodes, limit, code->code_lengths);
	ConvertBitDepthsToSymbols(code);
}
