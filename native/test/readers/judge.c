/* The weights that the package has for smaller pictures, for judge.mjs */
#include <emscripten.h>
#include <stdlib.h>
#include "../../areas.h"
#include "../../resize.h"
#include "judge.h"

/* How many pixels go into one block before Lanczos, in a row or in a column */
EMSCRIPTEN_KEEPALIVE int
block_side(int w, int h, int out_w, int out_h, int down)
{
	const PixelBlock block = resize_block(w, h, out_w, out_h);
	return down ? block.h : block.w;
}

/* The weights for all new samples, and for blocks of so many pixels */
EMSCRIPTEN_KEEPALIVE uint8_t *
weights(int kernel, int from, int to, int most, int side)
{
	Pair *table;
	int pairs;
	if (kernel == LANCZOS) {
		const Lanczos axis = blocks_axis(from, to, 0, side, most);
		from = axis.from;
		pairs = lanczos_table(&axis, &table);
	}
	else {
		const Areas axis = areas_axis(from, to, kernel == TWO_POINTS, most);
		pairs = areas_table(&axis, &table);
	}
	Evidence b = { 0 };
	put_table(&b, table, pairs, from, to);
	free(table);
	return finish_block(&b);
}
