/* Frames that show nothing new, in all formats for animations */
#pragma once
#include <stdint.h>
#include "contracts.h"

/* Browsers show a frame of up to 10 ms for 100 ms. So a longer one instead of two of them would change when people see what. */
enum { BRIEF_FRAME = 10 };
/* A file with fewer frames could look like a still picture to some program. */
enum { FEWEST_FRAMES = 2 };

/* The picture stays for `more` milliseconds after its own time. Returns how long a single frame has to show it then, or 0 if it takes another
 * frame. `most` is the longest time that the format can say. */
static inline uint32_t
longer_time(uint32_t time, uint32_t more, uint32_t most)
PROMISE(
	needs(most <= 0xffffff)
	writes()
	gives(returned == 0 || (time > BRIEF_FRAME && more > BRIEF_FRAME && returned <= most && returned == time + more))
)
{
	return time > BRIEF_FRAME && more > BRIEF_FRAME && time <= most && more <= most - time ? time + more : 0;
}
