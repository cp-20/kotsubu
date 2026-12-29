/* What a JPEG file says about the steps and the levels of its components, for the proofs of ../../jpeg-reader.c.
 *
 * A component gets its steps from the last table with its number in front of its first scan. Each scan
 * says which levels it has, and how many of their bits are still missing. The program here follows any
 * table, any level and any component. ../Spec/JpegTables.lean proves that these are the numbers of the
 * definition. The compiler doesn't see that, and nothing else changes these variables. */
#pragma once
#include <stdint.h>
#include "../../contracts.h"

/* Any of the four tables with steps, any level in the order of the file, and any component of the frame */
anything(any_steps);
anything(any_component);
#ifndef THE_WAVE
/* jpeg-squares.h declares it, too. A second time would change the program of proofs that have nothing to do with this. */
anything(any_level);
#endif

static struct {
	uint32_t at;                 /* the next table of the segment */
	int known, step;             /* Was there a table any_steps, and its number for this level */
	int begun, kept;             /* Had the component a scan, and what its step was then */
	int first, low;              /* the missing bits of its first level and of this one, or -1 for all */
	int wrong;                   /* The file breaks a rule. */
} said_dqt;

#define ANY_OF_TABLES (any_steps >= 0 && any_steps < 4 && any_level >= 0 && any_level < 64)
/* This is true unless the file breaks a rule. */
#define QUANT_KNOWN(...) (said_dqt.wrong || !ANY_OF_TABLES || (__VA_ARGS__))
#define QUANT_WRONG(was) (!was(said_dqt.wrong) || said_dqt.wrong)
/* The reader has the same table, */
#define QUANT_TABLES(r) QUANT_KNOWN(said_dqt.known == ((r)->quant_known >> (any_steps & 3) & 1) && \
	(!said_dqt.known || (r)->quant[any_steps & 3][any_level & 63] == said_dqt.step))
/* place() of the level. The reader has the steps of a component as int16_t, and steps above 32767 are negative there. */
#define STEP_PLACE ((zigzag[any_level & 63] & 7) << 3 | zigzag[any_level & 63] >> 3)
/* and the component has the same step and as many bits. One that isn't in the frame has nothing. */
#define COMPONENT_SAID(r) (any_component < 0 || any_component > 3 || QUANT_KNOWN(any_component >= (r)->components ? \
	!said_dqt.begun && !(r)->component[any_component & 3].seen : SAME_COMPONENT(&(r)->component[any_component & 3])))
#define SAME_COMPONENT(c) (said_dqt.begun == ((c)->seen != 0) && (!said_dqt.begun || ((c)->table & 3) != any_steps || (uint16_t) (c)->quant[STEP_PLACE] == said_dqt.kept) && \
	(c)->precision[0] == said_dqt.first && (c)->precision[any_level & 63] == said_dqt.low)
#define QUANT_SAID(r) (QUANT_TABLES(r) && COMPONENT_SAID(r))
/* What the reader has for jpeg_says_again() */
#define QUANT_NOW(r) (r)->quant_known >> (any_steps & 3) & 1, (r)->quant[any_steps & 3][any_level & 63]
/* A segment with tables doesn't change what is known about the component. */
#define ONLY_TABLES(was) (said_dqt.begun == was(said_dqt.begun) && said_dqt.kept == was(said_dqt.kept) && \
	said_dqt.first == was(said_dqt.first) && said_dqt.low == was(said_dqt.low))
/* The data in a TIFF file goes on with the tables of the reader, and these are right. */
#define jpeg_says_shared(r) __CPROVER_assert(QUANT_TABLES(r), "the data gets the steps of the file")

/* DQT: a segment begins. */
static void
jpeg_says_tables(void)
{
	said_dqt.at = 0;
}

/* The next table of the segment, which has n bytes */
static void
jpeg_says_table(const uint8_t *data, uint32_t n)
{
	if (said_dqt.wrong)
		return;
	__CPROVER_assert(said_dqt.at < n, "there is another table");
	const uint32_t size = data[said_dqt.at] >> 4, number = data[said_dqt.at] & 15;
	const uint32_t from = said_dqt.at + 1, left = n - from;
	if (size > 1 || number > 3 || left < (size ? 128 : 64)) {
		said_dqt.wrong = 1;
		return;
	}
	if (number == (uint32_t) any_steps && (uint32_t) any_level < 64) {
		said_dqt.known = 1;
		said_dqt.step = size ? data[from + 2 * (uint32_t) any_level] * 256 + data[from + 2 * (uint32_t) any_level + 1] : data[from + (uint32_t) any_level];
	}
	said_dqt.at = from + (size ? 128 : 64);
}

/* The frame begins. None of its components had a scan. */
static void
jpeg_says_frame(void)
{
	said_dqt.begun = 0;
	said_dqt.first = said_dqt.low = -1;
}

/* A scan with these levels has the component. table: the number of its steps. high: how many bits were missing, or 0 for all */
static void
jpeg_says_component(int component, int table, int first, int last, int high, int low)
{
	if (said_dqt.wrong || component != any_component)
		return;
	if (table == any_steps) {
		if (!said_dqt.known || (said_dqt.begun && said_dqt.kept != said_dqt.step)) {
			said_dqt.wrong = 1;
			return;
		}
		said_dqt.kept = said_dqt.step;
	}
	said_dqt.begun = 1;
	if (first && said_dqt.first < 0) {
		said_dqt.wrong = 1;
		return;
	}
	if (first <= any_level && any_level <= last) {
		if (said_dqt.low != (high ? high : -1)) {
			said_dqt.wrong = 1;
			return;
		}
		said_dqt.low = low;
	}
	if (!first)
		said_dqt.first = low;
}

/* The reader refuses a scan with this component because of this table or level, or of any if it's -1. The
 * program has found the same, if it follows them. So it does for some table and level if a valid file is refused. */
static void
jpeg_says_refused(int component, int table, int level)
{
	__CPROVER_assert(said_dqt.wrong || !ANY_OF_TABLES || component != any_component || (table >= 0 && table != any_steps) ||
		(level >= 0 && level != any_level), "the file breaks a rule");
	said_dqt.wrong = 1;
}

/* A file begins, */
static void
jpeg_says_file(void)
{
	said_dqt.at = 0;
	said_dqt.known = said_dqt.step = said_dqt.begun = said_dqt.kept = said_dqt.wrong = 0;
	said_dqt.first = said_dqt.low = -1;
}

/* or it goes on with the tables of another one, which had no picture. known, step: of the table and the level that the program follows */
static void
jpeg_says_again(int known, int step)
{
	jpeg_says_file();
	said_dqt.known = known;
	said_dqt.step = step;
}
