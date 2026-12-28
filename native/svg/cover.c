#include "cover.h"
#include <math.h>
#include <stdlib.h>

static inline int
least(int a, int b)
{
	return a < b ? a : b;
}

static inline int
most(int a, int b)
{
	return a > b ? a : b;
}

static inline int
between(int low, int v, int high)
{
	return least(most(low, v), high);
}

/* The closest multiple of 1 / PLACES. Also for numbers which are not finite. */
static inline int
place(double v)
{
	return limited_between(-FAR, floor(v * PLACES + 0.5), FAR);
}

/* Add the part of a line within one row: from x to end, height places down. */
static inline void
add_part(uint32_t *row, int edge, int x, int end, int height, int sign)
PROMISE(
	needs(edge >= 0 && edge <= MOST_SIDE * PLACES && edge % PLACES == 0 && object(row, sizeof(uint32_t) * (edge / PLACES + 2)))
	needs(x >= 0 && x <= edge && end >= 0 && end <= edge && height >= 0 && height <= PLACES && (sign == 1 || sign == -1))
	writes(bytes(row, sizeof(uint32_t) * (edge / PLACES + 2)))
)
{
	(void) edge;
	/* It only matters how much of it is in which column. */
	const int from = least(x, end), to = most(x, end);
	int i = from >> PLACE_BITS;
	const int last = to > from ? (to - 1) >> PLACE_BITS : i;
	int enters = from - i * PLACES, done = 0;
	if (i < last) {
		/* How far down it is, in 65536ths */
		const uint32_t slope = ((uint32_t) height << 16) / (uint32_t) (to - from);
		uint32_t down = 1 << 15;
		for (; i < last; i++)
		LOOP(
			writes(i, down, done, enters, bytes(row, sizeof(uint32_t) * (edge / PLACES + 2)))
			keeps(i >= 0 && i <= last && enters >= 0 && enters < PLACES && done >= 0 && done <= 65535)
			lessens(last - i)
		)
		{
			down += slope * (uint32_t) (PLACES - enters);
			const int part = (int) (down >> 16) - done;
			/* Twice the area on its left */
			const int beside = part * (enters + PLACES);
			row[i] += (uint32_t) (sign * (part * 2 * PLACES - beside));
			row[i + 1] += (uint32_t) (sign * beside);
			done += part;
			enters = 0;
		}
	}
	const int part = height - done, beside = part * (enters + to - last * PLACES);
	row[last] += (uint32_t) (sign * (part * 2 * PLACES - beside));
	row[last + 1] += (uint32_t) (sign * beside);
}

/* The same for a line which leaves the picture. It covers everything on its
 * right, so the part on the left of the picture is moved to the edge. */
static void
clip_part(uint32_t *row, int edge, int x, int end, int height, int sign)
PROMISE(
	needs(edge >= 0 && edge <= MOST_SIDE * PLACES && edge % PLACES == 0 && object(row, sizeof(uint32_t) * (edge / PLACES + 2)))
	needs(x >= -FAR && x <= FAR && end >= -FAR && end <= FAR && height >= 0 && height <= PLACES && (sign == 1 || sign == -1))
	writes(bytes(row, sizeof(uint32_t) * (edge / PLACES + 2)))
)
{
	const int first = between(0, x, edge), second = between(0, end, edge);
	int above = 0, below = 0;
	if (first != second) {
		const double slope = (double) height / (end - x);
		above = limited(slope * (first - x) + 0.5, height);
		below = limited(slope * (end - second) + 0.5, height - above);
	}
	if (!first)
		add_part(row, edge, 0, 0, above, sign);
	if (!second)
		add_part(row, edge, 0, 0, below, sign);
	add_part(row, edge, first, second, height - above - below, sign);
}

/* The first pixel of a row whose middle isn't on the left of this place, or the
 * width of the row */
static inline int
pixel_after(double x, int width)
PROMISE(needs(width >= 0) writes() gives(returned >= 0 && returned <= width))
{
	return limited(ceil(x / PLACES - 0.5), width);
}

/* A line that was kept can be this much further up, because a band can begin so many places below the first row. */
#define BELOW (MOST_SIDE * PLACES)

/* A line downwards, for pixels which are covered if their middle is */
static void
add_crisp(Cover *c, int x, int y, int x2, int y2, int sign)
PROMISE(
	needs(DRAWING(c) && INSIDE(c) && x >= -FAR && x <= FAR && y >= -FAR - BELOW && x2 >= -FAR && x2 <= FAR && y2 <= FAR && y <= y2)
	needs(sign == 1 || sign == -1)
	writes(whole(c->cells))
)
{
	/* The rows with a middle from y to y2. That is the first place of their
	 * lower half. */
	const int last = least((y2 + PLACES / 2 - 1) >> PLACE_BITS, c->height);
	const double slope = (double) (x2 - x) / most(y2 - y, 1);
	for (int row = most((y + PLACES / 2 - 1) >> PLACE_BITS, 0); row < last; row++)
	COUNTS(row, c->height, whole(c->cells))
	{
		const double at = x + slope * (row * PLACES + PLACES / 2 - y);
		row_of(c, row)[pixel_after(at, c->width)] += (uint32_t) (sign * FULL);
	}
}

/* The place that so many 2^24ths stand for, or the closest one from left to
 * right */
static inline int
place_within(int left, uint64_t exact, int right)
PROMISE(needs(left <= right) writes() gives(returned >= left && returned <= right))
{
	return between(left, (int) ((int64_t) exact >> 24), right);
}

/* Keep a line unless it is above or below all rows. */
static inline void
keep_line(Cover *c, int x, int y, int x2, int y2)
{
	Edges *const k = c->kept;
	c->spent += PRICE_EDGE;
	if (k->lost || y == y2 || most(y, y2) <= 0 || least(y, y2) >= c->height * PLACES)
		return;
	add_edge(k, (Edge) { x, y, x2, y2 });
}

static void
add_line(Cover *c, int x, int y, int x2, int y2)
PROMISE(
	needs(COVER(c) && INSIDE(c) && x >= -FAR && x <= FAR && y >= -FAR - BELOW && y <= FAR && x2 >= -FAR && x2 <= FAR && y2 >= -FAR - BELOW && y2 <= FAR)
	needs(c->kept == NULL || (y >= -FAR && y2 >= -FAR))
	writes(c->drawn.left, c->drawn.right, c->drawn.top, c->drawn.bottom, c->spent, whole(c->cells), heap; c->kept != NULL: bytes(c->kept, sizeof(Edges)))
	gives(INSIDE(c))
)
{
	int sign = 1;
	if (c->kept) {
		keep_line(c, x, y, x2, y2);
		return;
	}
	if (y > y2) {
		const int left = x, top = y;
		x = x2;
		y = y2;
		x2 = left;
		y2 = top;
		sign = -1;
	}
	const int edge = c->width * PLACES, bottom = least(y2, c->height * PLACES);
	int at = most(y, 0);
	if (at >= bottom) {
		c->spent += PRICE_EDGE;
		return;
	}
	c->spent += PRICE_EDGE + ((uint32_t) (bottom - at) * PRICE_ROW >> PLACE_BITS);
	const int left = least(x, x2), right = most(x, x2);
	c->drawn.left = least(c->drawn.left, most(left, 0) >> PLACE_BITS);
	c->drawn.right = most(c->drawn.right, least((right >> PLACE_BITS) + 2, c->width));
	c->drawn.top = least(c->drawn.top, at >> PLACE_BITS);
	c->drawn.bottom = most(c->drawn.bottom, ((bottom - 1) >> PLACE_BITS) + 1);
	/* This only matters because the outline doesn't end before the edge. */
	if (left >= edge)
		return;
	if (c->crisp) {
		add_crisp(c, x, y, x2, y2, sign);
		return;
	}
	const int inside = left >= 0 && right <= edge;
	/* How far to the right it goes per place downwards, in 2^24ths of a place */
	int64_t slope = 0;
	if (y < 0 || (at | (PLACES - 1)) < y2 - 1)
		slope = (int64_t) (x2 - x) * (1 << 24) / (y2 - y);
	uint64_t exact = (uint64_t) x * (1 << 24) + (1 << 23) + (uint64_t) slope * (uint64_t) (at - y);
	int now = y < 0 ? place_within(left, exact, right) : x;
	while (at < bottom)
	LOOP(
		writes(at, now, exact, whole(c->cells))
		keeps(at >= 0 && at <= bottom && now >= left && now <= right)
		lessens(bottom - at)
	)
	{
		const int row = at >> PLACE_BITS, end = least((row + 1) * PLACES, bottom);
		exact += (uint64_t) slope * (uint64_t) (end - at);
		const int next = end < y2 ? place_within(left, exact, right) : x2;
		uint32_t *cells = row_of(c, row);
		if (inside)
			add_part(cells, edge, now, next, end - at, sign);
		else
			clip_part(cells, edge, now, next, end - at, sign);
		now = next;
		at = end;
	}
}

void
cover_begin(Cover *c)
{
	c->drawn.left = c->width;
	c->drawn.top = c->height;
	c->drawn.right = c->drawn.bottom = c->drawn.x = c->drawn.y = 0;
	c->drawn.start = c->drawn.now = (Point) { 0, 0 };
}

void
cover_kept(Cover *c, Edges *k, int top)
{
	const int above = top * PLACES, below = above + c->height * PLACES;
	int left = 0;
	for (int i = 0; i < k->count; i++)
	LOOP(
		writes(i, left, COVER_STATE(c))
		keeps(i >= 0 && (i == 0 || i <= k->count) && left >= 0 && left <= i && INSIDE(c))
		lessens(i < k->count ? k->count - i : 0)
	)
	{
		const Edge e = edge_at(k, i);
		if (least(e.y, e.y2) < below)
			add_line(c, e.x, e.y - above, e.x2, e.y2 - above);
		if (most(e.y, e.y2) > below)
			put_edge(k, left++, e);
	}
	first_edges(k, left);
}

void
cover_line(Cover *c, Point to)
{
	const int x = place(to.x), y = place(to.y);
	add_line(c, c->drawn.x, c->drawn.y, x, y);
	c->drawn.now = to;
	c->drawn.x = x;
	c->drawn.y = y;
}

void
cover_edge(Cover *c, Point from, Point to)
{
	add_line(c, place(from.x), place(from.y), place(to.x), place(to.y));
}

void
cover_close(Cover *c)
{
	cover_line(c, c->drawn.start);
}

void
cover_move(Cover *c, Point to)
{
	cover_close(c);
	c->drawn.start = c->drawn.now = to;
	c->drawn.x = place(to.x);
	c->drawn.y = place(to.y);
}

/* The number of lines for a curve, from the fourth power of it */
static int
lines(double v)
{
	return v < 1e12 ? 1 + limited(sqrt(sqrt(v)), 999) : 1000;
}

/* A curve differs from n lines by at most its second derivative / (8 n^2).
 * Allow for 1/32 of a pixel. */
void
cover_quad(Cover *c, Point control, Point to)
{
	const Point o = c->drawn.now;
	const double bx = 2 * (control.x - o.x), by = 2 * (control.y - o.y);
	const double ax = to.x - o.x - bx, ay = to.y - o.y - by;
	const int n = lines((ax * ax + ay * ay) * (8 * 8));
	for (int i = 1; i < n; i++)
	LOOP(
		writes(i, COVER_STATE(c))
		keeps(i >= 1 && i <= n && INSIDE(c))
		lessens(n - i)
	)
	{
		const double t = (double) i / n;
		cover_line(c, (Point) { (ax * t + bx) * t + o.x, (ay * t + by) * t + o.y });
	}
	cover_line(c, to);
}

void
cover_cubic(Cover *c, Point control, Point other, Point to)
{
	const Point o = c->drawn.now;
	const double cx = 3 * (control.x - o.x), cy = 3 * (control.y - o.y);
	const double bx = 3 * (other.x - control.x) - cx, by = 3 * (other.y - control.y) - cy;
	const double ax = to.x - o.x - cx - bx, ay = to.y - o.y - cy - by;
	/* The second derivative is largest at one of the ends. */
	const double start = bx * bx + by * by, end = (3 * ax + bx) * (3 * ax + bx) + (3 * ay + by) * (3 * ay + by);
	const int n = lines((start > end ? start : end) * (8 * 8));
	for (int i = 1; i < n; i++)
	LOOP(
		writes(i, COVER_STATE(c))
		keeps(i >= 1 && i <= n && INSIDE(c))
		lessens(n - i)
	)
	{
		const double t = (double) i / n;
		cover_line(c, (Point) { ((ax * t + bx) * t + cx) * t + o.x, ((ay * t + by) * t + cy) * t + o.y });
	}
	cover_line(c, to);
}
