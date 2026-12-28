/* The options for which a caller chooses between ways, besides the quality. All defaults are 0, so a Settings without
 * them has these. ../src/engine/options.mjs has the names for callers, in the same order. */
#pragma once

/* Time against bytes, for about the same look */
enum Effort { EFFORT_BALANCED, EFFORT_FAST, EFFORT_SMALL };
/* Thin colored lines and edges against time and bytes */
enum Fineness { COLORS_AUTO, COLORS_SIMPLE, COLORS_FINE };
/* Only for WebP: exact pixels against bytes. NEAR may change them a little for a smaller lossless file. */
enum Exactness { LOSSLESS_AUTO, LOSSLESS_ALWAYS, LOSSLESS_NEAR, LOSSLESS_NEVER };

/* One number has the format of the result in its lowest four bits, and then these options in two bits each. */
#define FORMAT_IN(ways) ((ways) & 15)
#define EFFORT_IN(ways) ((enum Effort) ((ways) >> 4 & 3))
#define COLORS_IN(ways) ((enum Fineness) ((ways) >> 6 & 3))
#define LOSSLESS_IN(ways) ((enum Exactness) ((ways) >> 8 & 3))
#define WAYS_KNOWN(ways) (!((ways) >> 10) && EFFORT_IN(ways) <= EFFORT_SMALL && COLORS_IN(ways) <= COLORS_FINE)
