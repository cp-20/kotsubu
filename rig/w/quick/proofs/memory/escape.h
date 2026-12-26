/* Observe an arbitrary byte of a JPEG entropy-coded segment. A step
 * consumes one byte or a prefix of a vector. It can end at an FF but
 * must never pass over one. Earlier output stays in the same place.
 * See Spec/WriterEscape.lean. */
#pragma once

#ifdef CBMC
#define ESCAPE_PROOF(...) __VA_ARGS__
anything(escaped_byte);

typedef struct {
	int read, size;
	uint8_t value;
} EscapeWatch;

#define ESCAPE_PREFIX(w, p, i, to) ((w).read == (i) && (w).size == (to) && \
	whichever(escaped_byte, to, (p)[escaped_byte] == (w).value))

/* Check the input window against the pointer and count of the original
 * call. The program chooses where to end a step. The expected output uses
 * no lane, comparison, mask or count of the program. */
#define ESCAPE_STEP(w, input, all, stop, limit, width) do { \
	const int used_ = (stop) - (w).read; \
	__CPROVER_assert(used_ > 0 && used_ <= (width) && (stop) <= (limit), "a step consumes a nonempty prefix"); \
	__CPROVER_assert(every(j, width, j >= used_ - 1 || (input)[(all) - (w).read - 1 - j] != 255), "no FF before its last byte"); \
	const int zero_ = (input)[(all) - (stop)] == 255; \
	if (escaped_byte >= (w).size && escaped_byte < (w).size + used_ + zero_) { \
		const int at_ = escaped_byte - (w).size; \
		(w).value = at_ == used_ ? 0 : (input)[(all) - 1 - (w).read - at_]; \
	} \
	(w).read += used_; \
	(w).size += used_ + zero_; \
} while (0)

#define ESCAPE_COMMIT(o, n) do { \
	__CPROVER_assert((o) == target && (n) == check.size && check.read == take, "commit exactly the escaped prefix"); \
	output_used(o, n); \
} while (0)

#define ESCAPE_MORE(o, p, n) ({ \
	__CPROVER_assert((o) == target && (p) == original && (n) == left, "use the rest of the original bytes"); \
	add_reversed(o, p, n); \
})

#define ESCAPE_LAST(o, p, n) ({ \
	__CPROVER_assert((o) == w->out && (n) == 1 && *(p) == (TOP_BITS(w->bits, w->count) << (8 - w->count) | \
		((1u << (8 - w->count)) - 1)), "fill the last byte with ones"); \
	sent = 1; \
	add_bytes(o, p, n); \
})
#define ESCAPE_END(expr) ({ int result_ = (expr); \
	__CPROVER_assert(sent == (w->count != 0), "write the last byte exactly when it is partial"); result_; })

#else
#define ESCAPE_PROOF(...)
#define ESCAPE_COMMIT output_used
#define ESCAPE_MORE add_reversed
#define ESCAPE_LAST add_bytes
#define ESCAPE_END(expr) (expr)
#endif
