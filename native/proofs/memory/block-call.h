/* The arguments which actually reach write_block, before it can choose a
 * representation or count its length. In write_parts the counts at the end
 * are also the next positions in the two lists. */
#pragma once

typedef struct {
	const uint8_t *input, *literals;
	const Sequence *list;
	size_t first, first_literal, opening;
	size_t sequence, literal, run, size;
	size_t bytes, calls;
	int last;
} BlockCall;

#define REPORTED_BLOCK(c, b, data, length, final) ((c)->calls == before((c)->calls) + 1 && (c)->bytes == before((c)->bytes) + (length) && \
	(c)->input == (data) && (c)->size == (length) && (c)->last == (final) && (c)->list == (b)->list && (c)->literals == (b)->literals && \
	(c)->first == (b)->first && (c)->first_literal == (b)->first_literal && (c)->sequence == (b)->count && \
	(c)->literal == (b)->literal_count && (c)->run == (b)->run && \
	(c)->opening == ((b)->first < (b)->count ? (b)->list[(b)->first].literals : (b)->run))
