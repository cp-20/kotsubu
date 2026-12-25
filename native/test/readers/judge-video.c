/* What the reader of lossy WebP files has between a file and its result, for judge.mjs, if it makes smaller planes
 * without any pixels. This runs the reader's own code. */
#include <emscripten.h>
#include "../../exif.h"
#include "judge.h"

static void see(const Plane *p);
/* This is where a plane has everything. */
#define plane_free(p) (see(p), plane_free(p))
#include "../../webp-reader.c"

static struct {
	Evidence block;
	int orientation;
} seen;

static void
see(const Plane *p)
{
	put_reduction(&seen.block, p, seen.orientation);
}

/* The weights for a result with these sides, the smaller planes, and the same in complete macroblocks, for which
 * the levels of the result stand. Returns NULL if the reader needs pixels between. */
EMSCRIPTEN_KEEPALIVE uint8_t *
video(const uint8_t *file, int size, int w, int h)
{
	WebpFile f;
	if (webp_file(&f, file, size) || f.frames > 1)
		return NULL;
	WebpFrame only = { .place = { 0, 0, f.w, f.h }, .picture = f.still };
	if ((f.frames && webp_frame(&f, file, &only)) || only.place.w != f.w || only.place.h != f.h || only.picture.lossless || only.picture.translucent)
		return NULL;
	Evidence *const b = &seen.block;
	uint8_t *const planes = malloc(VP8_PLANES(w, h));
	*b = (Evidence) { 0 };
	seen.orientation = f.exif.at ? exif_orientation(file + f.exif.at, f.exif.size) : 1;
	/* There are no samples of a photo, and no frames. */
	put_number(b, 8);
	put_number(b, 0);
	put_number(b, 1);
	put_number(b, 0);
	put_number(b, 3);
	const int turned = seen.orientation >= 5, status = webp_read_planes(file, &only.picture, turned ? h : w, turned ? w : h, seen.orientation, planes);
	put_number(b, 1);
	put_number(b, 1);
	put_planes(b, planes, w, h, 0, 1, 1);
	put_number(b, 1);
	put_number(b, 3);
	put_planes(b, planes, w, h, 0, 16, 8);
	free(planes);
	uint8_t *const all = finish_block(b);
	if (!status)
		return all;
	free(all);
	return NULL;
}
