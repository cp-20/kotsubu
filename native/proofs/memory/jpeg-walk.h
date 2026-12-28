/* Which block of a baseline scan is the next one, for the proofs of ../../jpeg-reader.c.
 * ../Spec/JpegOrder.lean proves that it's the one of ITU-T T.81.
 *
 * The program here goes from block to block, and at a restart marker to the next segment. It only gets
 * the end of a block and how much its first level differs. What is in a block is up to the program in
 * jpeg-squares.h, which starts where this one is. The compiler doesn't see that, and nothing else
 * changes these variables. */
#pragma once
#include <stdint.h>
#include "../../contracts.h"

enum { WALK_GOING, WALK_WRONG };
static struct {
	uint64_t bit;          /* The next block begins there. All segments of the scan follow each other, without markers. */
	uint32_t sum[4];       /* the first level of the last block of each component, or 0 */
	int part;              /* the next block of the MCU */
	int x, y;              /* that MCU */
	int done;              /* MCUs since the last restart marker */
	int status;
	int lost;              /* No proof follows this kind of scan. If not, a status that is wrong means a file that isn't valid. */
} said_walk;
/* This is true, unless the file breaks a rule. */
#define WALK_KNOWN(...) (said_walk.status == WALK_WRONG || (__VA_ARGS__))
#define WALK_STATUS (said_walk.status == WALK_GOING || said_walk.status == WALK_WRONG)

/* A scan begins: at its first bit and its first MCU, and all sums are 0. */
static void
jpeg_says_first(void)
{
	said_walk.bit = 0;
	said_walk.sum[0] = 0;
	said_walk.sum[1] = 0;
	said_walk.sum[2] = 0;
	said_walk.sum[3] = 0;
	said_walk.part = 0;
	said_walk.x = 0;
	said_walk.y = 0;
	said_walk.done = 0;
	said_walk.status = WALK_GOING;
	said_walk.lost = 0;
}

/* A block of this component ends there. The MCU has so many parts. */
static void
jpeg_says_next(int parts, unsigned component, uint64_t end, int change)
{
	if (said_walk.status == WALK_WRONG)
		return;
	said_walk.bit = end;
	said_walk.sum[component & 3] += (uint32_t) change;
	said_walk.part++;
	if (said_walk.part < parts)
		return;
	said_walk.part = 0;
	said_walk.x++;
	said_walk.done++;
}

/* A row of MCUs ends. */
static void
jpeg_says_row_end(int across)
{
	if (said_walk.status == WALK_WRONG)
		return;
	__CPROVER_assert(!said_walk.part && said_walk.x == across, "the row is complete");
	said_walk.x = 0;
	said_walk.y++;
}

/* Behind a restart marker, the next segment begins at this bit. There is one marker after so many MCUs. */
static void
jpeg_says_restart(int interval, uint64_t first)
{
	if (said_walk.status == WALK_WRONG)
		return;
	__CPROVER_assert(!said_walk.part && said_walk.done == interval, "all MCUs in front of the marker have been read");
	said_walk.bit = first;
	said_walk.sum[0] = 0;
	said_walk.sum[1] = 0;
	said_walk.sum[2] = 0;
	said_walk.sum[3] = 0;
	said_walk.done = 0;
}
