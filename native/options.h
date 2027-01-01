/* The options for which a caller chooses between ways, besides the quality. All defaults are 0, so a Settings without
 * them has these. ../src/engine/options.mjs has the names for callers, in the same order. */
#pragma once

/* Time against bytes, for about the same look */
enum Effort { EFFORT_BALANCED, EFFORT_FAST, EFFORT_SMALL };
/* Thin colored lines and edges against time and bytes */
enum Fineness { COLORS_AUTO, COLORS_SIMPLE, COLORS_FINE };
/* Only for WebP: exact pixels against bytes */
enum Exactness { LOSSLESS_AUTO, LOSSLESS_ALWAYS, LOSSLESS_NEVER };

/* One number has the format of the result in its lowest four bits, and then these options in two bits each, whether to choose the quality, and at last the time. */
#define FORMAT_IN(ways) ((ways) & 15)
#define EFFORT_IN(ways) ((enum Effort) ((ways) >> 4 & 3))
#define COLORS_IN(ways) ((enum Fineness) ((ways) >> 6 & 3))
#define LOSSLESS_IN(ways) ((enum Exactness) ((ways) >> 8 & 3))
/* A picture or an animation then gets a quality of its own, and the given one only if it's too small for a guess: see look.h. */
#define LOOK_IN(ways) ((ways) >> 10 & 1)
/* How many ms a conversion should take on Cloudflare, times 10. 0 is the usual limit, see took.h. */
#define TIME_IN(ways) ((ways) >> 11 & NO_LIMIT)
enum { NO_LIMIT = (1 << 20) - 1 };
/* A quality can come together with how dense the screen is, times 100: see `dense` in look.h. 0 is a usual screen. */
#define QUALITY_IN(both) ((both) & 127)
#define DENSE_IN(both) (((both) >> 7) / 100.f)
#define WAYS_KNOWN(ways) ((ways) >= 0 && EFFORT_IN(ways) <= EFFORT_SMALL && COLORS_IN(ways) <= COLORS_FINE && LOSSLESS_IN(ways) <= LOSSLESS_NEVER)
