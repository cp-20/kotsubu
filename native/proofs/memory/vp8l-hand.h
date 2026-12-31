/* Start at the next candidate. The offset of a slot in that
 * circular order is independent of the number of complete laps. */
#pragma once

#define SLOT_AFTER(p, at) ((at) == (p)->groups.slots - 1 ? 0 : (at) + 1)
#define SLOT_DISTANCE(p, first, at) ((at) >= (first) ? (at) - (first) : (p)->groups.slots - (first) + (at))
#define SLOT_ORDER(p, first, other, chosen) (SLOT_DISTANCE(p, first, other) >= SLOT_DISTANCE(p, first, chosen))
