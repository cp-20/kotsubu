/* What save_profile() asks about the colors of this profile, and the answer it gets. */
#pragma once
static _Bool profile_checked, profile_srgb;
#define PROFILE_DECISION , profile_checked, profile_srgb
#define PROFILE_DECIDED(img, p, n) \
	gives(profile_checked == (!before((img)->profile.size) && FITS_PROFILE(p, n))) \
	gives(!profile_srgb || (profile_checked && COULD_BE_SRGB(p))) \
	gives(returned || before((img)->profile.size) || (img)->profile.size == (profile_checked && !profile_srgb ? (n) : 0))

static inline void
begin_profile_check(void)
{
	profile_checked = profile_srgb = 0;
}

static inline int
profile_answer(int result)
{
	__CPROVER_assert(!profile_checked, "check the colors once");
	profile_checked = 1;
	profile_srgb = result != 0;
	return result;
}

#define CHECK_PROFILE(bytes_, size_) ({ \
	const uint8_t *const data_ = (bytes_); \
	const size_t length_ = (size_); \
	__CPROVER_assert(data_ == p && length_ == n, "check the colors of this whole profile"); \
	profile_answer(profile_is_srgb(data_, length_)); \
})
