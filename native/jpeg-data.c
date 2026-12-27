#include "jpeg-data.h"
#include <stdlib.h>
#include <string.h>
#include "planned.h"

int
has_jpeg_profile(const uint8_t *data, int n)
{
	return n >= 14 && !memcmp(data, "ICC_PROFILE", 12);
}

void
take_jpeg_data(JpegData *d, int marker, const uint8_t *file, uint32_t start, int n)
{
	const uint8_t *const p = file + start;
	if (marker == 0xe1 && !d->orientation && n >= 6 && !memcmp(p, "Exif\0", 6)) {
		d->orientation = exif_orientation(p, n);
	}
	else if (marker == 0xe2 && has_jpeg_profile(p, n)) {
		const int part = p[12], parts = p[13];
		if (!part || part > parts || (d->parts && d->parts != parts) || d->start[part]) {
			d->parts = -1;
		}
		else {
			d->parts = parts;
			d->start[part] = start + 14;
			d->size[part] = n - 14;
		}
	}
}

/* The size of the profile, or 0 if there is none. The picture is still good if
 * something is missing, or if it's too large for save_profile(). */
static uint32_t
profile_size(const JpegData *d)
PROMISE(needs(object(d, sizeof(*d))) writes() gives(returned <= MOST_PROFILE))
{
	const int parts = d->parts;
	uint32_t size = 0;
	if (parts > 255)
		return 0;
	for (int i = 1; i <= parts; i++)
	LOOP(writes(i, size) keeps(i >= 1 && i <= 256 && size <= MOST_PROFILE) lessens(parts + 1 - i))
	{
		if (!d->start[i] || d->size[i] > MOST_PROFILE - size)
			return 0;
		size += d->size[i];
	}
	return size;
}

int
keep_jpeg_profile(const JpegData *d, Image *img)
{
	const uint32_t size = profile_size(d);
	if (!size)
		return 0;
	uint8_t *const profile = malloc(planned(size, PLAN_PROFILE));
	if (!profile)
		return 413;
	uint32_t done = 0;
	for (int i = 1; done < size && i < 256; i++)
	LOOP(writes(i, done, whole(profile)) keeps(i >= 1 && i <= 256 && done <= size) lessens(256 - i))
	{
		const uint32_t start = d->start[i], n = d->size[i];
		/* The file has all parts, and they fit, so this doesn't happen. */
		if (start > img->len || n > img->len - start || n > size - done)
			break;
		memcpy(profile + done, img->src + start, n);
		done += n;
	}
	const int status = save_profile(img, profile, size);
	free(profile);
	return status;
}
