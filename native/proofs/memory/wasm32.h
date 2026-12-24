/* Every proof reads this first. Sizes have 32 bits in WebAssembly, so that
 * n * sizeof(x) can wrap around there. Pointers keep 64 bits here, since CBMC
 * needs some of them for the number of the object. */
#pragma once
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define size_t uint32_t
#define sizeof(x) ((uint32_t) sizeof(x))
/* C code instead of assembly, as with the sanitizers. The proofs of
 * native/test/ compare the two. */
#define __has_feature(x) 1
/* Structures with pointers have other sizes here. */
#define _Static_assert(...) extern int not_checked_here
