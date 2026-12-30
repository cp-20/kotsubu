/* Integer decisions and interpolation in a color profile. Read the two
 * tables from profile.c, including the order of the six parts. */
#pragma once

#define PROFILE_SAMPLES 256u
#define CURVE_ENTRIES(n, size) ((n) >= 2 && (n) <= ((size) - 12) / 2)
#define CURVE_PARAMETERS(form) ((form) == 3 ? 5u : 7u)
#define CURVE_FITS(type, size, n, form) ((size) >= 12 && \
	(((type) == 0x63757276 && CURVE_ENTRIES(n, size)) || \
	((type) == 0x70617261 && ((form) == 3 || (form) == 4) && (size) >= 12 + 4 * CURVE_PARAMETERS(form))))
#define LIGHT_PLACE(v, n) ((v) * ((n) - 1))
#define LIGHT_SUM(a, b, part) ((a) * (255 - (part)) + (b) * (part))

#ifdef PROFILE_TAGS
static unsigned
profile_samples(void)
{
	return PROFILE_SAMPLES;
}

static uint32_t
profile_tag(unsigned k)
{
	return tags[k];
}

static int
profile_primary(unsigned channel, unsigned i)
{
	return primaries[channel][i];
}

static int
profile_curve(uint32_t type, uint32_t size, uint32_t n, unsigned form)
{
	return CURVE_FITS(type, size, n, form);
}

static unsigned
profile_place(unsigned v, unsigned n)
{
	return LIGHT_PLACE(v, n);
}

static unsigned
profile_sum(unsigned a, unsigned b, unsigned part)
{
	return LIGHT_SUM(a, b, part);
}
#endif
