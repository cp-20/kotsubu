/* How long a conversion takes, as far as somebody can tell this before it ends. Workers have no clock for that. */
#pragma once

typedef struct {
	float ms;                    /* without any new pixel, or 0 if nobody knows */
	float each;                  /* and for a new pixel */
} Took;
