/* One refinement code steps over r zeros and selects the next one.
 * Earlier nonzero coefficients need one correction bit each. */
#pragma once

#define RUN_PASSED(skipped, r) ((skipped) + (r) + 1)
#define RUN_INDEX(passed) ((passed) - 1)
#define RUN_BETWEEN(k, first, passed, taken) ((k) - (first) - RUN_INDEX(passed) - (taken))
#define RUN_BEFORE(last, first, all) ((last) - (first) - ((all) - 1))
#define RUN_LEFT(all, taken) ((all) - (taken))

#ifdef KNOWS_ZERO_RUNS
static int
jpeg_run_passed(int skipped, int r)
{
	return RUN_PASSED(skipped, r);
}

static int
jpeg_run_index(int passed)
{
	return RUN_INDEX(passed);
}

static int
jpeg_run_between(int k, int first, int passed, int taken)
{
	return RUN_BETWEEN(k, first, passed, taken);
}

static int
jpeg_run_before(int last, int first, int all)
{
	return RUN_BEFORE(last, first, all);
}

static int
jpeg_run_left(int all, int taken)
{
	return RUN_LEFT(all, taken);
}
#endif

#if defined(CBMC) && !defined(KNOWS_ZERO_RUNS)
/* An independently chosen bit. The mask of the negative values may
 * start in any state. Only a new nonzero value can add a sign. */
#define RUN_BIT (any_level & 63)
#define RUN_ON(set) (((set) >> RUN_BIT) & 1)
#define RUN_ADDED(was, now) (!((was) & ~(now)))
#define RUN_BOTH(f, was) (RUN_ADDED(was((f)->new), (f)->new) && RUN_ADDED(was((f)->negative), (f)->negative))
#define RUN_SIGNS(f, was) (RUN_BOTH(f, was) && !((f)->negative & ~(f)->new & ~was((f)->negative)))
#define RUN_DIGIT(mask, i) (RUN_BIT >= (i) && (((mask) >> ((RUN_BIT - (i)) & 63)) & 1))
#define RUN_NEW(old, e, k) (RUN_ON(old) || (RUN_BIT == ((k) & 63) && (uint32_t) (e) >> 16))
#define RUN_NEGATIVE(old, e, k) (RUN_ON(old) || (RUN_BIT == ((k) & 63) && (uint32_t) (e) >> 31))
#endif
