#include "jpeg-data.h"
#include <stdlib.h>
#include <string.h>

void
take_jpeg_data(JpegData *d, int marker, const uint8_t *file, uint32_t start, int n)
{
	const uint8_t *const p = file + start;
	if (marker == 0xe1 && !d->orientation && n >= 6 && !memcmp(p, "Exif\0", 6)) {
		d->orientation = exif_orientation(p, n);
	}
	else if (marker == 0xe2 && n >= 14 && !memcmp(p, "ICC_PROFILE", 12)) {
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

/* The picture is still good if something is missing, or if the profile is too
 * large for save_profile(). */
int
keep_jpeg_profile(const JpegData *d, Image *img)
{
	size_t size = 0;
	for (int i = 1; i <= d->parts; i++) {
		if (!d->start[i])
			return 0;
		size += d->size[i];
	}
	if (!size || size > MOST_PROFILE)
		return 0;
	uint8_t *const profile = malloc(size), *out = profile;
	if (!profile)
		return 413;
	for (int i = 1; i <= d->parts; i++) {
		memcpy(out, img->src + d->start[i], d->size[i]);
		out += d->size[i];
	}
	const int status = save_profile(img, profile, size);
	free(profile);
	return status;
}
