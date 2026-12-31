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
/* These two cases exhaust the observed colors. */
#ifdef FAX_LOOK
#define FAX_PICK needs(((unsigned) fax_color & 1) == FAX_LOOK)
#define FAX_COLOR ((unsigned) FAX_LOOK)
#else
#define FAX_PICK
#define FAX_COLOR ((unsigned) fax_color & 1)
#endif
#define FAX_WATCH ((unsigned) fax_symbol < 104 ? (unsigned) fax_symbol : 0)
#define FAX_KEY ((unsigned) any_place & ((1u << FAX_BITS) - 1))
#define FAX_STEP_KEY (FAX_KEY & ((1u << FAX_STEP_BITS) - 1))
#define FAX_LENGTH(code) (31u - (unsigned) __builtin_clz((unsigned) (code) | 1u))
/* The leading mark falls just outside the key. Each suffix is
 * written exactly once, even for a word of length FAX_BITS. */
#define FAX_PAD(code) ((FAX_BITS - FAX_LENGTH(code)) & 15u)
#define FAX_SLOT(code) (((unsigned) (code) << FAX_PAD(code)) & ((1u << FAX_BITS) - 1))
#define FAX_BEGINS(code) (FAX_PREFIX(FAX_KEY, FAX_LENGTH(code)) == (code))
#define FAX_READ(i) FAX_WORD(FAX_COLOR, i)
#define FAX_MATCH(i) FAX_BEGINS(FAX_READ(i))
#define FAX_WROTE(i) FAX_ENTRY(FAX_RUN(i), FAX_LENGTH(FAX_READ(i)))
#define FAX_OBSERVE(c) (c)->runs[FAX_COLOR][FAX_KEY]
#define FAX_STEPS(c) ((c)->steps[FAX_STEP_KEY] == FAX_ACTION(FAX_STEP_KEY))
/* Follow one input and one run. Nothing entered later can match
 * both this input and a different run of the same color. */
#define FAX_OWNS(c, limit) (FAX_STEPS(c) && (FAX_KEY / 2 != RAW_CODE || !FAX_OBSERVE(c)) && \
	(!FAX_MATCH(FAX_WATCH) || FAX_OBSERVE(c) == (FAX_WATCH < (limit) ? FAX_WROTE(FAX_WATCH) : 0)))
#define FAX_LIMIT(color, i) ((color) < FAX_COLOR ? 0u : (color) > FAX_COLOR ? 104u : (unsigned) (i))
#endif
