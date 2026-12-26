/* The codes of a JPEG file, and what is known while its bits are read. The
 * functions for both are in jpeg-bits.h. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"
#include "lines.h"

typedef struct {
	uint8_t counts[17], symbols[256];
	/* For codes with n bits: where they end, as 16 bits, and what leads from
	 * the code to its symbol, modulo 256. Limits never go down. */
	uint16_t limit[17];
	uint32_t offset[17];
	int known;
} Codes;

/* What a file can define at a time: four for first coefficients, then four for
 * the others */
enum { MOST_CODES = 8, AC = 4 };

/* The bytes of a scan without the zero behind each 0xff. They are in reverse
 * order, so the first of eight bytes that are loaded together comes out on
 * top. */
typedef struct {
	uint64_t bits;                 /* the next ones, from the top */
	uint32_t count;                /* how many are valid, in the lowest six bits */
	int at;                        /* where the next eight bytes are */
	int floor;                     /* `at` may not be lower at the start of an MCU */
	int end;                       /* the last byte */
	int over;                      /* it is followed by a marker */
	uint8_t *bytes;                /* INPUT_ROOM */
} Bits;
/* This is several times as much as the largest MCU, see MCU_BYTES. */
enum { INPUT_ROOM = 21504 };
