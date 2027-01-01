/* The functions of pixels.h for samples of 8 and 16 bits */
#pragma once
#include "state.h"

void hevc_build_8(const Strip *r, Tree *t, int column, uint16_t lefts[3][2 * SIDE]);
void hevc_build_16(const Strip *r, Tree *t, int column, uint16_t lefts[3][2 * SIDE]);
void hevc_empty_8(const Strip *r, int column);
void hevc_empty_16(const Strip *r, int column);
void hevc_before_8(const Strip *r);
void hevc_before_16(const Strip *r);
void hevc_after_8(const Strip *r);
void hevc_after_16(const Strip *r);

static inline void
hevc_build(int wide, const Strip *r, Tree *t, int column, uint16_t lefts[3][2 * SIDE])
{
	(wide ? hevc_build_16 : hevc_build_8)(r, t, column, lefts);
}

static inline void
hevc_empty(int wide, const Strip *r, int column)
{
	(wide ? hevc_empty_16 : hevc_empty_8)(r, column);
}

static inline void
hevc_before(int wide, const Strip *r)
{
	(wide ? hevc_before_16 : hevc_before_8)(r);
}

static inline void
hevc_after(int wide, const Strip *r)
{
	(wide ? hevc_after_16 : hevc_after_8)(r);
}
