/* Rectangles of pixels. */
#pragma once

typedef struct {
	int x, y, w, h;
} Rect;

static inline int
rect_empty(Rect a)
{
	return a.w <= 0 || a.h <= 0;
}

static inline int
rect_contains(Rect a, Rect b)
{
	return a.x <= b.x && a.y <= b.y && a.x + a.w >= b.x + b.w && a.y + a.h >= b.y + b.h;
}

/* The smallest one which contains both. */
static inline Rect
rect_join(Rect a, Rect b)
{
	if (rect_empty(a))
		return b;
	if (rect_empty(b))
		return a;
	const int x = a.x < b.x ? a.x : b.x, y = a.y < b.y ? a.y : b.y;
	const int right = a.x + a.w > b.x + b.w ? a.x + a.w : b.x + b.w;
	const int bottom = a.y + a.h > b.y + b.h ? a.y + a.h : b.y + b.h;
	return (Rect) { x, y, right - x, bottom - y };
}
