/* When only the last symbol ends behind the alpha data, libwebp can still
 * read it. It finds old bits there, where our reader sees zeros. */
#pragma once
#include "../alpha-reader.h"

static int
cut_alpha(const AlphaReader *a)
{
	return a && a->packed && a->packed->lenient && too_far(&a->packed->bits);
}
