/* Reduces brightness and colors separately, for the lossy encoder. JPEG files
 * store both like WebP files do, so that nothing has to become RGB. */
#pragma once
#include <stddef.h>
#include <stdint.h>

/* One of the three planes */
typedef struct Plane Plane;

/* A direction: the pixels of the picture before and after the reduction. The
 * plane has `samples` of the source for each `per` pixels. */
typedef struct {
	int before, after, samples, per;
} Side;

/* The samples are those of JPEG files, and the results those of WebP files,
 * which have colors at half the size. The EXIF orientation applies to the
 * result. That goes to out, whose rows are stride bytes apart, and consists
 * of complete macroblocks: what is behind the picture repeats its edge.
 * Returns NULL if memory runs out. */
Plane *plane_new(Side x, Side y, int orientation, int color, uint8_t *out, int stride);
void plane_free(Plane *p);

/* The source rows that a new one needs, at most */
int plane_window(const Plane *p);
/* The first row that is still necessary */
int plane_next(const Plane *p);
/* Finish what depends on rows before `end` only. rows starts with row
 * `first`. Up to 15 bytes behind each row are read, and one more row. */
void plane_rows(Plane *p, const uint8_t *rows, size_t stride, int first, int end);
