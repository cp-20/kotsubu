/* The samples of TIFF files as they are in decompressed rows, to samples with eight bits */
#pragma once
#include "tiff-tags.h"

/* Undo the prediction of a row, and give the samples eight bits: from 0 to 255, or the number in
 * a palette. Those of L*a*b* keep 16 bits. Returns where they are: in `raw` or in `line`. */
const uint8_t *tiff_samples(const Tiff *t, const uint8_t *raw, uint8_t *line);
/* The bytes of such a row, without the slack */
size_t tiff_line_bytes(const Tiff *t);

/* For some kinds, libtiff has predictions which don't begin with each row of a strip or tile, but
 * after so many samples. All files are like this, because no other program writes them. `at` is
 * how many there were since then. The line has to be the same for all rows. */

/* Undo the prediction of a row of units with shared colors, which has so many bytes. */
const uint8_t *tiff_shared_samples(const Tiff *t, const uint8_t *raw, uint8_t *line, size_t bytes, size_t *at);

/* PixarLog data has the differences of logarithms with 11 bits. */
void tiff_pixar_table(const Tiff *t, uint16_t table[2048]);
void tiff_pixar_samples(const Tiff *t, const uint16_t table[2048], const uint8_t *raw, uint8_t *line, size_t *at);
