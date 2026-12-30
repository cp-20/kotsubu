/* AVIF or WebP for a still picture. An AVIF file is usually smaller, but takes longer. What decides here is known before
 * anybody reads the pixels. webp-choice.h looks at them, for pictures that are smaller without losses. */
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "contracts.h"

typedef struct {
	int w, h;                    /* 0 if nobody knows */
} Sides;

/* The size that the header of a JPEG, PNG or WebP file says, without turning it */
Sides first_look(const uint8_t *file, size_t length);

/* So few pixels are usually a smaller WebP file, because the head of an AVIF file alone has about 300 bytes. `type` is the first
 * byte of the source: for photos, AVIF is better from fewer pixels on. */
int is_tiny(int type, int w, int h);

/* Whether to write a WebP file because an AVIF file would take too long. `type` is the first byte of the source, which has
 * so many bytes, and this size. The result fits into the bounds, where 0 is none. */
int must_hurry(int type, size_t length, Sides source, int bound_w, int bound_h);
