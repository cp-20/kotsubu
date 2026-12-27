/* How far a block of compressed data is written, for the proofs of ../../deflate-blocks.c.
 *
 * This small program goes through the list of a block like sequences() in ../Spec/WriterInputs.lean:
 * a run of literals and then a match for each sequence, and in the end the run behind the last one.
 * It has places in the list of the block, never a pointer of the writer. The functions that add codes
 * call it: each one needs that its literals or its match are the next ones. Which bits it adds for them
 * is what deflate_four() and the functions behind it promise, one code after the other.
 *
 * If a run is longer than what is left, only these literals are written. A test, and no proof, says that
 * the runs of a list have exactly the literals of the block: see block_runs().
 *
 * prove.mjs refuses each function that changes these variables, unless it stands here. */
#pragma once

static struct {
	size_t literal, sequence;      /* the next ones */
	size_t until;                  /* Here comes the match, or the end. */
	int ended;                     /* It has the code for the end. */
} written;

/* The next run: up to the match of the next sequence, or up to the end */
static void
written_run(const Block *b)
{
	const size_t run = written.sequence < b->count ? b->list[written.sequence].literals : b->run, left = b->literal_count - written.literal;
	written.until = written.literal + (run < left ? run : left);
}

static void
written_begin(const Block *b)
{
	written.literal = b->first_literal;
	written.sequence = b->first;
	written.ended = 0;
	written_run(b);
}

static void
written_literals(size_t n)
{
	written.literal += n;
}

static void
written_match(void)
{
	written.sequence++;
}

static void
written_end(void)
{
	written.ended = 1;
}

/* In promises: so many literals from this place on are the next ones. */
#define NEXT_LITERALS(place, n) ((place) == written.literal && written.literal <= written.until && (n) <= written.until - written.literal)
/* The next one is this match. */
#define NEXT_MATCH(place) ((place) == written.sequence && written.literal == written.until)
/* The writer is at the same place. */
#define WRITTEN_UP_TO(p) (written.literal == (p)->literal && written.sequence == (p)->sequence && written.until == (p)->literal + (p)->run)
/* Everything is written, except for the code of the end. */
#define WRITTEN_ALL(b) (written.sequence == (b)->count && written.literal == written.until)
