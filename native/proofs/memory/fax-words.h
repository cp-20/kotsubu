/* The lookup tables for ITU-T T.4. Each run code in tiff-fax.c has
 * a leading one outside the word so that leading zeros count. The two
 * colors share all codes from 1792 samples on. */
#pragma once

#define FAX_WORD(color, i) ((i) < 91 ? codes[color][i] : long_codes[(i) - 91])
#define FAX_RUN(i) ((i) < 64 ? (i) : ((i) - 63u) * 64u)
#define FAX_ENTRY(run, n) (16u * (unsigned) (run) + (unsigned) (n))
#define FAX_PREFIX(key, n) ((1u << (n)) + ((key) >> (FAX_BITS - (n))))
#define FAX_ACTION(key) ((key) >= 64 ? FAX_ENTRY(3, 1) : (key) >= 48 ? FAX_ENTRY(4, 3) : \
	(key) >= 32 ? FAX_ENTRY(2, 3) : (key) >= 16 ? FAX_ENTRY(7, 3) : (key) >= 8 ? FAX_ENTRY(8, 4) : \
	(key) >= 6 ? FAX_ENTRY(5, 6) : (key) >= 4 ? FAX_ENTRY(1, 6) : \
	(key) == 3 ? FAX_ENTRY(6, 7) : (key) == 2 ? FAX_ENTRY(0, 7) : 0u)

#ifdef FAX_WORDS_READ
static unsigned
fax_word(unsigned color, unsigned i)
{
	return FAX_WORD(color, i);
}

static unsigned
fax_run(unsigned i)
{
	return FAX_RUN(i);
}

static unsigned
fax_entry(unsigned run, unsigned n)
{
	return FAX_ENTRY(run, n);
}

static unsigned
fax_prefix(unsigned key, unsigned n)
{
	return FAX_PREFIX(key, n);
}

static unsigned
fax_action(unsigned key)
{
	return FAX_ACTION(key);
}
#else
anything(fax_color);
anything(fax_symbol);
#define FAX_COLOR ((unsigned) fax_color & 1)
#define FAX_WATCH ((unsigned) fax_symbol < 104 ? (unsigned) fax_symbol : 0)
#define FAX_KEY ((unsigned) any_place & ((1u << FAX_BITS) - 1))
#define FAX_STEP_KEY (FAX_KEY & ((1u << FAX_STEP_BITS) - 1))
#define FAX_LENGTH(code) (31u - (unsigned) __builtin_clz((unsigned) (code) | 1u))
#define FAX_BEGINS(code) (FAX_PREFIX(FAX_KEY, FAX_LENGTH(code)) == (code))
#define FAX_READ(i) FAX_WORD(FAX_COLOR, i)
#define FAX_MATCH(i) FAX_BEGINS(FAX_READ(i))
#define FAX_WROTE(i) FAX_ENTRY(FAX_RUN(i), FAX_LENGTH(FAX_READ(i)))
#define FAX_OBSERVE(c) (c)->runs[FAX_COLOR][FAX_KEY]
#define FAX_STEPS(c) ((c)->steps[FAX_STEP_KEY] == FAX_ACTION(FAX_STEP_KEY))
/* If the cell is filled, owner is a matching word already entered.
 * Conversely any matching word already entered owns the cell. */
#define FAX_OWNS(c, owner, limit) (FAX_STEPS(c) && ((owner) == 104 ? FAX_OBSERVE(c) == 0 : \
	((owner) < (limit) && FAX_MATCH(owner) && FAX_OBSERVE(c) == FAX_WROTE(owner))) && \
	(FAX_WATCH >= (limit) || !FAX_MATCH(FAX_WATCH) || (owner) == FAX_WATCH))
#define FAX_LIMIT(color, i) ((color) < FAX_COLOR ? 0u : (color) > FAX_COLOR ? 104u : (unsigned) (i))
#define FAX_ADDED(i) do { \
	if ((unsigned) color == FAX_COLOR && FAX_MATCH(i)) owner = (i); \
} while (0)
#endif
