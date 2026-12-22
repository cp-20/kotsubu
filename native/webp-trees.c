/* Preserve the VP8L bitstream while taking qsort, repeated linear searches
 * and memmoves out of the many small Huffman tables built for each icon.
 * The pinned encoder supplies RLE preprocessing and the canonical codes.
 */
#include "src/utils/huffman_encode_utils.h"
#define VP8LCreateHuffmanTree original_tree
#include "src/utils/huffman_encode_utils.c"
#undef VP8LCreateHuffmanTree

/* Stable sort by ascending frequency. Input is already ordered by decreasing
 * symbol, the encoder's tie-break when removing the two lightest nodes.
 * Use the caller's spare tree space as scratch.
 */
static void
sort_leaves(HuffmanTree *a, int n, uint32_t max_count)
{
	if (n <= 24) {
		for (int i = 1; i < n; i++) {
			HuffmanTree item = a[i];
			int j = i;
			while (j && a[j - 1].total_count > item.total_count) {
				a[j] = a[j - 1];
				j--;
			}
			a[j] = item;
		}
		return;
	}

	HuffmanTree *src = a;
	HuffmanTree *dst = a + n;
	for (unsigned shift = 0; max_count; shift += 8, max_count >>= 8) {
		int offsets[256] = { 0 };
		for (int i = 0; i < n; i++)
			offsets[(src[i].total_count >> shift) & 255]++;
		int pos = 0;
		for (int i = 0; i < 256; i++) {
			int size = offsets[i];
			offsets[i] = pos;
			pos += size;
		}
		for (int i = 0; i < n; i++) {
			unsigned bucket = (src[i].total_count >> shift) & 255;
			dst[offsets[bucket]++] = src[i];
		}
		HuffmanTree *tmp = src;
		src = dst;
		dst = tmp;
	}
	if (src != a)
		memcpy(a, src, n * sizeof(*a));
}

static int
take_min(const HuffmanTree *nodes, int n, int *leaf, int *parent, int end)
{
	if (*leaf < n && (*parent == end ||
			nodes[*leaf].total_count <= nodes[*parent].total_count))
		return (*leaf)++;
	return (*parent)++;
}

/* The sum of the two lightest nodes is nondecreasing. Keep the sorted
 * leaves and the new parents in two FIFO queues. On a tie, the node that
 * was inserted first wins. Children precede parents in the same array,
 * so a reverse pass suffices to assign depths without recursion.
 */
static void
build_lengths(const uint32_t *counts, int symbols, HuffmanTree *nodes,
	int limit, uint8_t *lengths)
{
	for (uint32_t floor = 1;; floor *= 2) {
		int n = 0;
		uint32_t maximum = 0;
		for (int i = symbols - 1; i >= 0; i--) {
			if (counts[i]) {
				uint32_t count = counts[i] < floor ? floor : counts[i];
				nodes[n++] = (HuffmanTree) { count, i, 0, 0 };
				if (count > maximum)
					maximum = count;
			}
		}
		if (!n)
			return;
		if (n == 1) {
			lengths[nodes[0].value] = 1;
			return;
		}
		sort_leaves(nodes, n, maximum);
		int leaf = 0, parent = n;
		const int root = 2 * n - 2;
		for (int next = n; next <= root; next++) {
			int a = take_min(nodes, n, &leaf, &parent, next);
			int b = take_min(nodes, n, &leaf, &parent, next);
			nodes[next].total_count = nodes[a].total_count + nodes[b].total_count;
			nodes[a].pool_index_left = nodes[b].pool_index_left = next;
		}
		nodes[root].pool_index_right = 0;
		int deepest = 0;
		for (int i = root - 1; i >= 0; i--) {
			int p = nodes[i].pool_index_left;
			int depth = nodes[p].pool_index_right + 1;
			nodes[i].pool_index_right = depth;
			if (i < n) {
				if (depth > deepest)
					deepest = depth;
				lengths[nodes[i].value] = (uint8_t) depth;
			}
		}
		if (deepest <= limit)
			return;
	}
}

void
VP8LCreateHuffmanTree(uint32_t *counts, int limit, uint8_t *work,
	HuffmanTree *nodes, HuffmanTreeCode *code)
{
	memset(work, 0, code->num_symbols);
	OptimizeHuffmanForRle(code->num_symbols, work, counts);
	build_lengths(counts, code->num_symbols, nodes, limit, code->code_lengths);
	ConvertBitDepthsToSymbols(code);
}
