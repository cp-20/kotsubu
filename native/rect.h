/* Rectangles of pixels. */
#pragma once

typedef struct {
	int x, y, w, h;
} Rect;

/* In promises: it is inside of a picture of this size. */
#define IN_CANVAS(r, width, height) ((r).x >= 0 && (r).y >= 0 && (r).w >= 0 && (r).h >= 0 && (r).w <= (width) && (r).h <= (height) && \
	(r).x <= (width) - (r).w && (r).y <= (height) - (r).h)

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

/* What of it is inside of a picture with these sides */
static inline Rect
rect_inside(Rect a, int w, int h)
{
	const int x = a.x > 0 ? a.x : 0, y = a.y > 0 ? a.y : 0, right = a.x + a.w < w ? a.x + a.w : w, bottom = a.y + a.h < h ? a.y + a.h : h;
	return right > x && bottom > y ? (Rect) { x, y, right - x, bottom - y } : (Rect) { 0 };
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
