/* What the proof of png_read_profile() in ../../png-reader.c knows about a color profile. png_info_compressed() and
 * png_info_profile() in png-info.h are the decisions, and ../Spec/PngProfileSame.lean proves that they are those of the
 * definition if the decompressor gives the bytes of the stream. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "save-profile.h"

typedef struct {
	size_t name;                   /* the first zero of the chunk, or 80 or its end */
	size_t begins;                 /* the first byte of the stream in the chunk, or 0 */
	size_t had;                    /* so many bytes are decompressed */
	uint8_t value;                 /* number any_profile_byte of them */
	int calls;                     /* of the decompressor */
	_Bool enough, looked;          /* Its first call has given all bytes that we asked for or that there are, and is_profile() has seen them. */
	_Bool counts, large;           /* Is it a profile for these samples, and is it larger than a result can keep? */
	_Bool whole;                   /* The stream is complete, and has as many bytes as the profile says. */
	_Bool saved, fits;             /* It went to save_profile(), and its header allows a copy. */
} PngProfileSays;

/* png-reader.c has a variable for one profile. */
#define PROFILE_SAYS , profile_says PROFILE_DECISION
/* Any place in the chunk, and any byte of the profile */
#define PNG_PLACE ((uint32_t) any_png_place)
#define PROFILE_BYTE ((uint32_t) any_profile_byte)
#define PROFILE_LETTERS(p, a, b, c, d) ((p)[0] == (a) && (p)[1] == (b) && (p)[2] == (c) && (p)[3] == (d))
#define PROFILE_COUNTS(rgb, start, had) ((had) >= 132 && (had) <= PNG_NUMBER(start, 0) && \
	((rgb) ? PROFILE_LETTERS((start) + 16, 'R', 'G', 'B', ' ') : PROFILE_LETTERS((start) + 16, 'G', 'R', 'A', 'Y')) && \
	PROFILE_LETTERS((start) + 36, 'a', 'c', 's', 'p') && PNG_NUMBER(start, 128) <= (PNG_NUMBER(start, 0) - 132) / 12)

/* The gamma counts unless there is a profile for these samples, even one that says sRGB. No profile is skipped:
 * everything that has a stream is decompressed, except for gray samples without a gamma, and then up to its end if it
 * can be of use. */
#define PROFILE_TOLD(gives, status, img, type, gamma, before) \
	gives((status) || !profile_says.begins || (!((type) & 2) && !before(*(gamma))) || profile_says.calls >= 1) \
	gives((status) || !profile_says.calls || profile_says.looked == profile_says.enough) \
	gives((status) || !profile_says.counts || !((type) & 2) || profile_says.large || profile_says.calls == 2) \
	gives((status) || *(gamma) == (profile_says.counts && (!((type) & 2) || profile_says.large || profile_says.whole) ? 0 : before(*(gamma)))) \
	gives((status) || profile_says.saved == (profile_says.counts && ((type) & 2) && !profile_says.large && profile_says.whole)) \
	gives((status) || before((img)->profile.size) || !profile_says.saved || profile_checked == profile_says.fits) \
	gives((status) || before((img)->profile.size) || (img)->profile.size == (profile_says.saved && profile_says.fits && !profile_srgb ? profile_says.had : 0)) \
	gives((status) || before((img)->profile.size) || PROFILE_BYTE >= (img)->profile.size || (img)->profile.bytes[PROFILE_BYTE] == profile_says.value)

/* Both calls get the whole stream, and the second one goes on behind what the first one has given. */
#define PNG_READ_PROFILE(decompressor, bytes_, length, output, done, stop) ({ \
	ZlibReader *const z_ = (decompressor); \
	const uint8_t *const in_ = (bytes_); \
	uint8_t *const win_ = (output); \
	size_t *const pos_ = (done); \
	const size_t n_ = (length), end_ = (stop); \
	__CPROVER_assert(z_ == z && in_ == data + at && n_ == n && pos_ == &had && *pos_ == profile_says.had && \
		profile_says.calls <= 1 && end_ == (profile_says.calls ? (size_t) PNG_NUMBER(start, 0) + 1 : 132), \
		"give the whole stream, and ask for the header and the number of parts, or for one byte more than the profile has"); \
	__CPROVER_assert(ZLIB_DUTY(z_, n_, *pos_) && z_->told.arrived == (profile_says.calls ? n_ : 0) && z_->told.written == *pos_, \
		"the first call begins with the stream, and the next one goes on"); \
	__CPROVER_assert(PROFILE_BYTE >= *pos_ || win_[PROFILE_BYTE] == profile_says.value, "the bytes in front are still there"); \
	const size_t had_ = *pos_; \
	const int result_ = zlib_read(z_, in_, n_, win_, pos_, end_); \
	if (PROFILE_BYTE >= had_ && PROFILE_BYTE < *pos_) \
		profile_says.value = win_[PROFILE_BYTE]; \
	profile_says.whole = profile_says.calls && result_ == ZLIB_END && *pos_ == PNG_NUMBER(start, 0); \
	if (!profile_says.calls) \
		profile_says.enough = result_ == ZLIB_FULL || result_ == ZLIB_END; \
	profile_says.had = *pos_; \
	profile_says.calls++; \
	result_; \
})
#define PNG_IS_PROFILE(kind, from, count) ({ \
	const int kind_ = (kind); \
	const uint8_t *const from_ = (from); \
	const size_t count_ = (count); \
	__CPROVER_assert(kind_ == type && from_ == start && count_ == profile_says.had && profile_says.calls == 1, "look at the start of the profile"); \
	const int is_ = is_profile(kind_, from_, count_); \
	__CPROVER_assert(!is_ == !png_info_profile(kind_ & 2 ? 1 : 0, from_, count_), "the decision of the definition"); \
	profile_says.looked = 1; \
	profile_says.counts = is_ != 0; \
	profile_says.large = PNG_NUMBER(from_, 0) > MOST_PROFILE; \
	is_; \
})
#define PNG_SAVE_PROFILE(image, bytes_, length) ({ \
	Image *const img_ = (image); \
	const uint8_t *const p_ = (bytes_); \
	const size_t n_ = (length); \
	__CPROVER_assert(img_ == img && p_ == profile && n_ == profile_says.had && profile_says.whole && !profile_says.saved && \
		(PROFILE_BYTE >= n_ || p_[PROFILE_BYTE] == profile_says.value), "keep all bytes of the stream"); \
	profile_says.saved = 1; \
	profile_says.fits = FITS_PROFILE(p_, n_); \
	save_profile(img_, p_, n_); \
})
/* In start(): the chunk that read_info() has found */
#define PNG_ASK_PROFILE(image, kind, bytes_, length, output) ({ \
	Image *const img_ = (image); \
	const uint8_t *const p_ = (bytes_); \
	const size_t n_ = (length); \
	const int kind_ = (kind); \
	int *const gamma_ = (output); \
	__CPROVER_assert(!asked && img_ == img && kind_ == r->type && p_ == img->src + r->profile && n_ == r->profile_size && gamma_ == &r->gamma, \
		"the profile of this picture"); \
	asked = 1; \
	png_read_profile(img_, kind_, p_, n_, gamma_); \
})
