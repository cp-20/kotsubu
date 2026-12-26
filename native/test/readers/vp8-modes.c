/* The bytes that the reader gets from the compiler, including the space between rows. */
#include <stdio.h>
#include "vp8/tables.h"

static void
table(const void *data, size_t size)
{
	const unsigned char *bytes = data;
	for (size_t i = 0; i < size; i++)
		printf("%u%c", bytes[i], i + 1 < size ? ' ' : '\n');
}

int
main(void)
{
#define SHOW(t) table(t, sizeof(t))
	SHOW(vp8_dc_steps);
	SHOW(vp8_ac_steps);
	SHOW(vp8_token_probs);
	SHOW(vp8_update_probs);
	SHOW(vp8_mode_probs);
	return 0;
}
