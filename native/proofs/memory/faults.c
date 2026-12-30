/* prove.mjs has to find what is wrong in the functions whose names begin with
 * bad, before it proves anything else. The other ones are right. */
#include <wasm_simd128.h>
#include "contracts.h"
#include "lines.h"
#include "gif-reader.c"
#include "png-progress.h"
#include "png-reader.h"
#include "simd.h"

/* Every view of either argument reads the same bytes. Proof: values */
void
good_vector_parameter(vec v, v128_t w)
PROMISE(needs(1) writes())
{
	__CPROVER_assert((uint16_t) v.h[0] == v.b[0] + 256 * v.b[1], "a halfword reads two bytes");
	__CPROVER_assert((w.w[3] >> 16) == w.b[14] + 256 * w.b[15], "the top bytes of a word");
}

/* The bytes are free, even in two arguments to one function. Proof: values */
void
bad_vector_parameter(vec v, v128_t w)
PROMISE(needs(1) writes())
{
	__CPROVER_assert(v.b[0] == v.b[1] || v.b[0] == w.b[0], "three independent bytes can differ");
}

static const int table[4] = { 1, 2, 3, 4 };
static int state;
int unknown(int n);

/* A loop contract can forget even the contents of a static const array
 * used through a volatile load. Check the constant again on every pass. */
void
good_kept_bytes(int n)
PROMISE(needs(n >= 1 && n <= 16) writes())
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n)
	{
		const vec v = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);
		__CPROVER_assert(v.b[i] == 15 - i, "constant bytes in a loop");
	}
}

void
bad_kept_bytes(int n)
PROMISE(needs(n >= 1 && n <= 16) writes())
{
	for (int i = 0; i < n; i++)
	COUNTS(i, n)
	{
		const vec v = KEPT8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 0, 1);
		__CPROVER_assert(v.b[i] == 15 - i, "constant bytes in a loop");
	}
}

void
bad_index(int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0 && n <= 4) writes(whole(p)))
{
	p[n] = 0;
}

void
good_index(int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0 && n < 4) writes(whole(p)))
{
	p[n] = 0;
}

/* The product wraps around for 1 << 30. */
void
bad_size(int n)
PROMISE(needs(n > 0) writes(heap))
{
	int *p = malloc(n * sizeof(int));
	if (p)
		p[n - 1] = 0;
	free(p);
}

void
good_size(int n)
PROMISE(needs(n > 0 && n < 1 << 29) writes(heap))
{
	int *p = malloc(n * sizeof(int));
	if (p)
		p[n - 1] = 0;
	free(p);
}

/* Proof: conversions */
int
bad_conversion(double v)
PROMISE(needs(1) writes())
{
	return v < 100 ? (int) v : 100;
}

/* Proof: conversions */
int
good_conversion(double v)
PROMISE(needs(1) writes() gives(returned <= 100))
{
	return v > 0 && v < 100 ? (int) v : 100;
}

/* There can be no memory left. */
void
bad_block(void)
PROMISE(needs(1) writes(heap))
{
	int *p = malloc(sizeof(int));
	*p = 1;
	free(p);
}

int
bad_leftover(void)
PROMISE(needs(1) writes(heap) gives(heap_now == before(heap_now)))
{
	return malloc(4) != NULL;
}

void *
good_leftover(int n)
PROMISE(
	needs(n >= 8 && n < 1 << 20 && heap_known)
	writes(heap)
	gives(heap_now == before(heap_now) + (returned ? n : 0))
	gives(heap_most <= before(heap_most) + n)
)
{
	free(malloc(8));
	return malloc(n);
}

/* 413 is only right if a request has failed, see heap_can_fail in wasm32.h. */
int
bad_refusal(int n)
PROMISE(needs(n >= 1 && n <= 8) writes(heap) gives(returned != 413 || heap_can_fail))
{
	void *const p = malloc(n);
	free(p);
	return n == 8 ? 413 : 0;
}

/* Another call that changes the heap doesn't make anybody forget why. */
int
good_refusal(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	void *const p = calloc(n, 4);
	good_size(n);
	if (!p)
		return 413;
	void *const more = realloc(p, 8 * n);
	free(more ? more : p);
	return more ? 0 : 413;
}

/* The promise of good_refusal() doesn't excuse others, */
int
bad_refusal_of_caller(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	return good_refusal(n) == 413 || n == 9 ? 413 : 0;
}

/* but they can pass its answer on. */
int
good_refusal_of_caller(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	const int status = good_refusal(n);
	good_size(8);
	return status;
}

/* Whoever can do without a block has no reason for 413 if there is none. */
int
bad_optional(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	void *const p = try_malloc(n);
	free(p);
	return p ? 0 : 413;
}

int
good_optional(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	void *const cache = try_malloc(n), *const p = malloc(n);
	free(cache);
	free(p);
	return p ? 0 : 413;
}

/* A promise that doesn't say why it fails makes all requests of a function optional for its callers. */
int
good_attempt(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap))
{
	return good_refusal(n);
}

int
good_without_attempt(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	return good_attempt(n) ? good_refusal(n) : 0;
}

int
bad_attempt(int n)
PROMISE(needs(n >= 8 && n <= 16) writes(heap) gives(returned != 413 || heap_can_fail))
{
	return good_attempt(n);
}

/* It can have any value, not only the one at the start. */
int
bad_state(void)
PROMISE(needs(1))
{
	return table[state];
}

int
bad_result(int n)
PROMISE(needs(n >= 0) gives(returned > n))
{
	return n;
}

void
bad_write(int *p)
PROMISE(needs(object(p, 2 * sizeof(int))) writes(p[0]))
{
	p[1] = 0;
}

int
bad_free(void)
PROMISE(needs(1) writes(heap))
{
	int *p = malloc(sizeof(int));
	if (!p)
		return 0;
	*p = 1;
	free(p);
	return *p;
}

int
bad_call(int n)
PROMISE(needs(1))
{
	return unknown(n);
}

/* Nobody has declared this function, but CBMC has code for it. */
int
bad_undeclared(int c)
PROMISE(needs(c == '1') writes() gives(returned != 0))
{
	return isdigit(c);
}

/* For CBMC, 1 << -1 is 0. */
int
bad_shift_in_words(int n)
PROMISE(needs(n >= 0 && n <= 7) writes() gives(returned == 1 << (n - 1)))
{
	return n ? 1 << (n - 1) : 0;
}

/* This only seems to say that the sum isn't too large. */
int
bad_sum_in_words(int a, int b)
PROMISE(needs(a >= 0 && b >= 0 && a + b >= 0) writes() gives(returned >= 0))
{
	return a + b;
}

int
bad_quotient_in_words(int a, int b)
PROMISE(needs(a >= 0 && a <= 100 && b >= 0 && b <= 10) writes() gives(returned == a / b || b == 0))
{
	return b ? a / b : 0;
}

int
bad_shift_in_keeps(int n)
PROMISE(needs(n >= 0 && n <= 9) writes())
{
	int bits = 0;
	for (int i = 0; i < n; i++)
	LOOP(writes(i, bits) keeps(i >= 0 && i <= n && bits <= 1 << (i - 1) * 4) lessens(n - i))
		bits = 0;
	return bits;
}

/* Nobody proves this one, so the functions that call it have to look at its words. Proof: trusted */
static int
same_or_next(int n)
PROMISE(needs(1) writes() gives(returned == n || returned == n + 1))
{
	return n;
}

int
bad_trusted_words(int n)
PROMISE(needs(1) writes())
{
	return same_or_next(n);
}

/* The next one doesn't have to, although the returned value could be anything there until the
 * promise is over. */
static int
good_next(int n)
PROMISE(needs(n >= 0 && n <= 9) writes() gives(returned - 1 == n && returned <= 10))
{
	return n + 1;
}

int
good_after_next(int n)
PROMISE(needs(n >= 0 && n <= 8) writes() gives(returned == n + 2))
{
	return good_next(n) + 1;
}

/* What stands in front of a calculation can say that it is possible. */
int
good_words(int a, int b, int n)
PROMISE(
	needs(a >= 0 && a <= 1000 && b >= 0 && b <= 1000 && a + b >= 10)
	needs(n >= 0 && n <= 7)
	writes()
	gives(n == 0 || returned == (a + b) / n << (n - 1))
)
{
	return n ? (a + b) / n << (n - 1) : 0;
}

/* CBMC only knows about such a function that it gives the same for the same number. */
_Bool __CPROVER_uninterpreted_known(int n);

int
good_uninterpreted(int n)
PROMISE(needs(__CPROVER_uninterpreted_known(n)) writes() gives(__CPROVER_uninterpreted_known(returned)))
{
	return n;
}

/* Nobody calls this function, but a list has its address. */
static void
good_listed(int *p)
PROMISE(needs(object(p, 4 * sizeof(int))) writes(whole(p)))
{
	good_index(p, 3);
}

void (*const listed[])(int *p) = { good_listed };

int
bad_caller(int *p)
PROMISE(needs(object(p, 4 * sizeof(int))) writes(whole(p)))
{
	good_index(p, 4);
	return 0;
}

/* What good_index writes isn't known afterwards. */
int
bad_belief(int *p)
PROMISE(needs(object(p, 4 * sizeof(int))) writes(whole(p)))
{
	p[1] = 1;
	good_index(p, 0);
	return table[p[1]];
}

/* Proof: unwind bad_wait.0:3 */
void
bad_wait(int n)
PROMISE(needs(1))
{
	while (n) {}
}

int
bad_loop(int n)
PROMISE(needs(n >= 0))
{
	int i = 0;
	while (i != n)
	LOOP(writes(i) keeps(i >= 0 && i <= n) lessens(n - i))
		i += n > 100 ? 0 : 1;
	return i;
}

int
good_loop(int n)
PROMISE(needs(n >= 0) gives(returned == n))
{
	int i = 0;
	while (i != n)
	LOOP(writes(i) keeps(i >= 0 && i <= n) lessens(n - i))
		i++;
	return i;
}

/* LOOP can be a part of another macro. */
#define COUNTS_DOWN(n) LOOP(writes(n) keeps(n >= 0) lessens(n))

int
good_loop_in_macro(int n)
PROMISE(needs(n >= 0) gives(returned == 0))
{
	while (n)
	COUNTS_DOWN(n)
		n--;
	return n;
}

/* It ends, and nothing else matters. */
int
good_countdown(unsigned n)
PROMISE(needs(1))
{
	while (n)
	LOOP(writes(n) lessens(n))
		n--;
	return n;
}

/* It ends, but with more passes than n: the last value is below 0. */
int
bad_countdown(int n)
PROMISE(needs(n >= 0 && n <= 1000))
{
	while (n > -3)
	LOOP(writes(n) keeps(n >= -3) lessens(n))
		n--;
	return n;
}

/* This loop is in library/c.c. */
int
bad_comparison(const char *p, int n)
PROMISE(needs(n >= 0 && object(p, n)))
{
	return memcmp(p, "text", n);
}

int
good_comparison(const char *p, int n)
PROMISE(needs(n >= 0 && object(p, n)))
{
	return memcmp(p, p, n);
}

int
bad_search(const char *p, int n)
PROMISE(needs(n >= 0 && n < 1 << 20 && object(p, n)))
{
	return memchr(p, 1, n + 1) != NULL;
}

int
good_search(const char *p, int n)
PROMISE(needs(n >= 0 && object(p, n)))
{
	return memchr(p, 1, n) != NULL;
}

/* Only the promise reads what isn't there, and it doesn't matter. */
int
good_promise(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0) gives(returned || p[n] == table[n]))
{
	return n > 3 || p[n] != table[n];
}

int
bad_promise(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0) gives(returned || p[n] == table[n]))
{
	return 0;
}

/* The same is true for a loop. */
int
good_loop_promise(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0) gives(returned == n))
{
	int i = 0;
	while (i < n)
	LOOP(writes(i) keeps(i >= 0 && i <= n && (p[n] || 1)) lessens(n - i))
		i++;
	return i;
}

/* The code behind a promise is checked again. */
int
bad_read(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0 && n <= 5))
{
	int sum = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, sum)
		sum ^= p[i];
	return sum;
}

int
good_read(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && n >= 0 && n <= 4))
{
	int sum = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, sum)
		sum ^= p[i];
	return sum;
}

/* The parameter hides the variable with this name. */
void
good_hidden(int (*state)[2])
PROMISE(needs(object(state, 4 * sizeof(int))) writes(whole(state)))
{
	state[1][1] = 0;
}

/* CBMC unwinds these loops by itself. */
void
bad_plain_loop(int *p)
PROMISE(needs(object(p, 4 * sizeof(int))) writes(p[0]))
{
	for (int i = 0; i < 2; i++)
		p[i] = 0;
}

void
good_plain_loop(int *p)
PROMISE(needs(object(p, 4 * sizeof(int))) writes(whole(p)))
{
	for (int i = 0; i < 4; i++)
		p[i] = 0;
}

/* The first loop has no LOOP, and the other one does.
 * Proof: unwind bad_mixed_loops.0:6 */
int
bad_mixed_loops(int n)
PROMISE(needs(n >= 0))
{
	int i = 0, sum = 0;
	for (int k = 0; k < 5; k++)
		sum |= table[k];
	while (i != n)
	LOOP(writes(i) keeps(i >= 0 && i <= n) lessens(n - i))
		i++;
	return sum;
}

/* Proof: unwind good_mixed_loops.0:5 */
int
good_mixed_loops(int n)
PROMISE(needs(n >= 0))
{
	int i = 0, sum = 0;
	for (int k = 0; k < 4; k++)
		sum |= table[k];
	while (i != n)
	LOOP(writes(i) keeps(i >= 0 && i <= n) lessens(n - i))
		i++;
	return sum;
}

/* It reads one more in the last pass. */
int
bad_walk(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 64 && object(p, sizeof(int) * n)))
{
	const int *const start = p;
	int sum = 0;
	for (; n > 0; n--)
	LOOP(
		writes(n, p, sum)
		keeps(n >= 0 && n <= entered(n) && together(p, start) && moved(p, start) == sizeof(int) * (entered(n) - n))
		lessens(n)
	)
	{
		remember(p, start);
		sum ^= p[1];
		p++;
	}
	return sum;
}

int
good_walk(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 64 && object(p, sizeof(int) * n)))
{
	const int *const start = p;
	int sum = 0;
	for (; n > 0; n--)
	LOOP(
		writes(n, p, sum)
		keeps(n >= 0 && n <= entered(n) && together(p, start) && moved(p, start) == sizeof(int) * (entered(n) - n))
		lessens(n)
	)
	{
		remember(p, start);
		sum ^= p[0];
		p++;
	}
	return sum;
}

/* Any of them can be 4. */
int
bad_every(const int *p, int i)
PROMISE(needs(object(p, 8 * sizeof(int)) && i >= 0 && i < 8 && every(k, 8, p[k] >= 0 && p[k] <= 4)))
{
	return table[p[i]];
}

int
good_every(const int *p, int i)
PROMISE(needs(object(p, 8 * sizeof(int)) && i >= 0 && i < 8 && every(k, 8, p[k] >= 0 && p[k] < 4)))
{
	return table[p[i]];
}

/* Nothing satisfies this. */
int
bad_needs(int n)
PROMISE(needs(n > 1 && n < 1))
{
	return table[n];
}

anything(k);
static int numbers[2000];
#define SMALL whichever(k, 2000, numbers[k] < 4)

/* Only one entry is wrong afterwards. */
void
bad_table(void)
PROMISE(needs(SMALL) writes(whole(numbers)) gives(SMALL))
{
	numbers[1999] = 4;
}

void
good_table(int i)
PROMISE(needs(i >= 0 && i < 2000 && SMALL) writes(whole(numbers)) gives(SMALL))
{
	numbers[i] = 3;
}

/* Another number doesn't have to be small. */
int
bad_look_up(int i)
PROMISE(needs(i >= 0 && i < 2000 && SMALL) gives(returned < 4))
{
	return numbers[i];
}

/* Proof: choose */
int
good_look_up(int i)
PROMISE(needs(i >= 0 && i < 2000 && SMALL && choose(k, i)) gives(returned < 4))
{
	return numbers[i];
}

/* The second number doesn't have to be small.
 * Proof: choose */
int
bad_chosen_user(int i)
PROMISE(needs(i >= 0 && i < 1999 && whichever(k, 1999, numbers[k] < 4) && choose(k, i)) gives(returned < 4))
{
	return good_look_up(i + 1);
}

/* What is known about one of the numbers can be about another arbitrary one. */
anything(other);
/* Proof: choose */
void
good_other(void)
PROMISE(needs(SMALL && choose(k, other)) writes() gives(whichever(other, 2000, numbers[other] < 4)))
{
}

/* The arbitrary number can also be an element of an array. */
extern int several[2];
extern const int anything_several;
/* Proof: choose */
int
good_element(int i)
PROMISE(needs(i >= 0 && i < 2000 && whichever(several[1], 2000, numbers[several[1]] < 4) && choose(several[1], i)) writes() gives(returned < 4))
{
	return numbers[i];
}

/* This is only true for the chosen one.
 * Proof: choose */
void
bad_element(int i)
PROMISE(needs(i >= 0 && i < 2000 && choose(several[1], i)) writes() gives(several[1] == i))
{
}

/* Not all of them are small after the second write. */
int
bad_table_user(int i)
PROMISE(needs(i >= 0 && i < 2000 && SMALL) writes(whole(numbers)))
{
	good_table(i);
	numbers[i] = 5;
	return good_look_up(0);
}

/* This proves it for one number, but it says that it's true for all of them.
 * Proof: choose */
void
bad_choice(int i)
PROMISE(needs(i >= 0 && i < 2000 && choose(k, i)) writes(whole(numbers)) gives(SMALL))
{
	numbers[i] = 3;
}

/* A block that can be replaced by another one */
#define NUMBERS(p, room) (object(p, sizeof(*p)) && object(room, sizeof(*room)) && \
	growing(*p, *room, sizeof(int) * *room) && *room >= 0 && *room <= 4)

/* It's still there if it is large enough. */
int
good_growth(int **p, int *room, int n)
PROMISE(
	needs(n >= 0 && n <= 4 && NUMBERS(p, room))
	writes(pointer(*p), *room, heap)
	frees(*p)
	gives(renewed(*p, *room, sizeof(int) * *room) && *room >= 0 && *room <= 4 && (!returned || *room >= n))
)
{
	if (n > *room) {
		free(*p);
		*p = malloc(sizeof(int) * n);
		*room = *p ? n : 0;
	}
	return *room >= n;
}

/* It says that the block is still there. */
int
bad_growth(int **p, int *room)
PROMISE(
	needs(NUMBERS(p, room))
	writes(pointer(*p), *room, heap)
	frees(*p)
	gives(renewed(*p, *room, sizeof(int) * *room) && *room >= 0 && *room <= 4)
)
{
	free(*p);
	return 1;
}

int
good_growth_user(int **p, int *room)
PROMISE(needs(NUMBERS(p, room)) writes(pointer(*p), *room, heap) frees(*p))
{
	return good_growth(p, room, 2) ? (*p)[1] : 0;
}

/* The old block may be gone. */
int
bad_growth_user(int **p, int *room)
PROMISE(needs(NUMBERS(p, room)) writes(pointer(*p), *room, heap) frees(*p))
{
	const int *const old = *p;
	good_growth(p, room, 2);
	return old ? old[0] : 0;
}

/* The same block has the same numbers. And CBMC knows where p points to, or it
 * would never end. */
int
good_old_block(int **p, int *room)
PROMISE(needs(NUMBERS(p, room)) writes(pointer(*p), *room, heap; *p != NULL: whole(*p)) frees(*p) gives(returned == 1))
{
	const int *const old = *p;
	const int size = *room;
	if (old)
		(*p)[0] = 1;
	good_growth(p, room, 2);
	return size && *room == size ? old[0] : 1;
}

int
bad_depth(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 4 && object(p, 4 * sizeof(int))))
{
	return n ? bad_depth(p, n - 1) : p[4];
}

int
good_depth(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 4 && object(p, 4 * sizeof(int))))
{
	return n ? good_depth(p, n - 1) : p[3];
}

/* Nothing satisfies these two promises either, but only the values in a table tell. */
int
bad_same_place(const int *p, int n, int i)
PROMISE(needs(n > 3 && n < 1000 && object(p, sizeof(int) * n) && i == 3 && p[i] < p[3]))
{
	return p[n];
}

int
bad_facts(uint32_t a, uint32_t b)
PROMISE(needs(a < 4 && a == b && PRODUCT(a, 3) < PRODUCT(b, 3)))
{
	return table[a + 8];
}

int
good_facts(uint32_t a, uint32_t b)
PROMISE(needs(a < 4 && a == b) gives(PRODUCT(a, 3) == PRODUCT(b, 3)))
{
	return table[a];
}

/* Without the option, a proof doesn't know what the name stands for. */
uint32_t
bad_product(uint32_t a, uint32_t b)
PROMISE(needs(a < 4 && b < 4) gives(returned == PRODUCT(a, b)))
{
	return a * b;
}

/* Proof: products */
uint32_t
good_product(uint32_t a, uint32_t b)
PROMISE(needs(a < 4 && b < 4) gives(returned == PRODUCT(a, b)))
{
	return a * b;
}

/* Proof: products */
uint32_t
bad_sum(uint32_t a, uint32_t b)
PROMISE(needs(1) gives(returned == PRODUCT(a, b)))
{
	return a * b + (a == 1000 && b == 3);
}

/* The comment is only for the first of these functions. */
/* Proof: products */
uint32_t good_neighbor(uint32_t a, uint32_t b) PROMISE(needs(1) gives(returned == PRODUCT(a, b)));
uint32_t bad_neighbor(uint32_t a, uint32_t b) PROMISE(needs(1) gives(returned == PRODUCT(a, b)));

uint32_t
good_neighbor(uint32_t a, uint32_t b)
{
	return a * b;
}

uint32_t
bad_neighbor(uint32_t a, uint32_t b)
{
	return a * b;
}

/* Rounding a byte after halving it. Both an incorrect result and an empty
 * precondition have to fail, though two different solvers check them.
 * Proof: floats */
unsigned
good_half_byte(uint8_t x)
PROMISE(writes() gives(returned == (x + 1u) / 2))
{
	const float half = x * 0.5f;
	return (unsigned) (half + 0.5f);
}

/* Proof: floats */
unsigned
bad_half_byte(uint8_t x)
PROMISE(writes() gives(returned == (x + 1u) / 2))
{
	const float half = x * 0.5f;
	return (unsigned) half;
}

/* Proof: floats */
unsigned
bad_empty_float(float x)
PROMISE(needs(x >= 1 && x < 1) writes() gives(returned == 1))
{
	return 1;
}

/* z3 proves each gives() and keeps() on its own, and then everything else. All of that counts. Proof: z3 */
int
bad_alone_promise(const int *p, int i)
PROMISE(needs(i >= 0 && i < 4 && object(p, 4 * sizeof(int))) writes() gives(returned == p[i]) gives(returned == p[0]))
{
	return p[i];
}

/* Proof: z3 */
int
bad_alone_rest(const int *p, int i)
PROMISE(needs(i >= 0 && i <= 4 && object(p, 4 * sizeof(int))) writes() gives(returned == 1 + i))
{
	return table[i];
}

/* Proof: z3 */
int
bad_alone_end(int i)
PROMISE(needs(i > 3 && i < 4) writes() gives(returned == i))
{
	return table[i];
}

/* Proof: z3 */
void
bad_alone_loop(int *p, int n)
PROMISE(needs(n > 3 && n <= 1000 && object(p, n * sizeof(int))) writes(whole(p)) gives(p[3] == 3))
{
	for (int i = 0; i < n; i++)
	LOOP(writes(i, whole(p)) keeps(i >= 0 && i <= n) keeps(i <= 3 || p[3] == 3) lessens(n - i))
		p[i] = i & 62;
}

/* Proof: z3 */
void
good_alone_loop(int *p, int n)
PROMISE(needs(n > 3 && n <= 1000 && object(p, n * sizeof(int))) writes(whole(p)) gives(p[3] == 3))
{
	for (int i = 0; i < n; i++)
	LOOP(writes(i, whole(p)) keeps(i >= 0 && i <= n) keeps(i <= 3 || p[3] == 3) lessens(n - i))
		p[i] = i & 63;
}

#define LINES(p, lines, size) \
	needs(lines >= 1 && lines <= 1 << 13 && size >= 1 && size <= 1 << 13 && PRODUCT(lines, size) <= 1 << 26) \
	needs(object(p, sizeof(*p) * PRODUCT(lines, size)))

/* One entry too far, but only in the last line */
void
bad_line(int *p, int lines, int size, int i)
PROMISE(LINES(p, lines, size) needs(i >= 0 && i < lines) writes(whole(p)))
{
	p[line_start(i, lines, size) + size] = 0;
}

void
good_line(int *p, int lines, int size, int i)
PROMISE(LINES(p, lines, size) needs(i >= 0 && i < lines) writes(whole(p)))
{
	p[line_start(i, lines, size) + size - 1] = 0;
}

/* The same with the words of lines.h */
int
bad_walks(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 64 && object(p, sizeof(*p) * n)))
{
	int sum = 0;
	WALKS(p);
	for (; n > 0; n--, p++)
	LOOP(writes(n, p, sum) keeps(n >= 0 && n <= entered(n) && WALKED(p, 4 * (entered(n) - n))) lessens(n))
	{
		AGAIN(p);
		sum ^= p[1];
	}
	return sum;
}

int
good_walks(const int *p, int n)
PROMISE(needs(n >= 0 && n <= 64 && object(p, sizeof(*p) * n)))
{
	int sum = 0;
	WALKS(p);
	for (; n > 0; n--, p++)
	LOOP(writes(n, p, sum) keeps(n >= 0 && n <= entered(n) && WALKED(p, 4 * (entered(n) - n))) lessens(n))
	{
		AGAIN(p);
		sum ^= p[0];
	}
	return sum;
}

/* Each call can bring p to another place. */
void
some_place(const int **p)
PROMISE(needs(object(p, sizeof(*p))) writes(*p))
{
	*p = table;
}

void
other_place(const int **p)
PROMISE(needs(object(p, sizeof(*p))) writes(pointer(*p)))
{
	*p = table;
}

/* The first one lacks pointer(). Without that, CBMC believes that both places
 * are the same. */
int
bad_pointer(void)
PROMISE(gives(returned))
{
	const int *a, *b;
	some_place(&a);
	some_place(&b);
	return a == b;
}

int
bad_places(void)
PROMISE(gives(returned))
{
	const int *a, *b;
	other_place(&a);
	other_place(&b);
	return a == b;
}

/* A structure as a whole doesn't need that for the pointers in it. */
typedef struct {
	const int *numbers;
	int n;
} Numbers;

void
some_numbers(Numbers *a)
PROMISE(needs(object(a, sizeof(*a))) writes(*a))
{
	a->numbers = table;
}

int
bad_numbers(void)
PROMISE(gives(returned))
{
	Numbers a, b;
	some_numbers(&a);
	some_numbers(&b);
	return a.numbers == b.numbers;
}

void
next_place(const int **p)
PROMISE(
	needs(object(p, sizeof(*p)) && within(&table[0], *p, &table[3]))
	writes(pointer(*p))
	gives(points(*p, before(*p) + 1))
)
{
	++*p;
}

int
good_places(void)
PROMISE(gives(returned == 3))
{
	const int *p = table;
	next_place(&p);
	next_place(&p);
	return *p;
}

/* Any of the places can be behind the table. */
int
bad_entry(const int *places, int n)
PROMISE(
	needs(n >= 0 && n <= 8 && object(places, sizeof(*places) * 8))
	needs(any_entry >= 8 || (uint32_t) places[any_entry] <= 4)
)
{
	int sum = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, sum)
		sum ^= any_of(places + i, table[places[i]]);
	return sum;
}

int
good_entry(const int *places, int n)
PROMISE(
	needs(n >= 0 && n <= 8 && object(places, sizeof(*places) * 8))
	needs(any_entry >= 8 || (uint32_t) places[any_entry] < 4)
)
{
	int sum = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, sum)
		sum ^= any_of(places + i, table[places[i]]);
	return sum;
}

/* Both kinds of numbers are proven one after the other. The place is wrong for
 * one of them. */
#ifndef NEGATIVE
#define NEGATIVE (n < 0)
#endif
/* Proof: cases NEGATIVE */
int
bad_case(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && (NEGATIVE ? n < 0 && n >= -4 : n >= 0 && n <= 4)) writes())
{
	return p[n < 0 ? -n - 1 : n];
}

/* Proof: cases NEGATIVE */
int
good_case(const int *p, int n)
PROMISE(needs(object(p, 4 * sizeof(int)) && (NEGATIVE ? n < 0 && n >= -4 : n >= 0 && n < 4)) writes())
{
	return p[n < 0 ? -n - 1 : n];
}

/* Two conditions have four combinations. Only the last one is wrong. */
#ifndef IS_LAST
#define IS_LAST (i == 3)
#endif
/* Proof: cases NEGATIVE IS_LAST */
int
bad_cases(const int *p, int n, int i)
PROMISE(needs(object(p, 4 * sizeof(int)) && (NEGATIVE ? n < 0 : n >= 0 && n < 4) && (IS_LAST ? i == 3 : i >= 0 && i < 3)) writes())
{
	return p[n < 0 ? i : i == 3 ? n : n + 1];
}

/* Only one of these parts has the check that fails, */
/* Proof: parts 3 */
int
bad_part(const int *p, int i)
PROMISE(needs(i >= 0 && i < 4 && object(p, 4 * sizeof(int))) writes() gives(returned == p[i]) gives(returned == p[0]))
{
	return p[i];
}

/* also with z3, */
/* Proof: z3; parts 2 */
int
bad_part_alone(const int *p, int i)
PROMISE(needs(i >= 0 && i <= 4 && object(p, 4 * sizeof(int))) writes() gives(returned == 1 + i))
{
	return table[i];
}

/* and only one notices that nothing gets to the end. */
/* Proof: parts 3 */
int
bad_part_end(int i)
PROMISE(needs(i > 3 && i < 4) writes() gives(returned == i))
{
	return table[i];
}

/* These promises are only about success, and there is none. */
int
bad_never(int *p, int i)
PROMISE(needs(object(p, sizeof(int))) writes(*p) gives(!returned || *p == i))
{
	*p = i + (i < 0);
	return *p != i && i >= 0;
}

int *
bad_nothing(int *p, int i)
PROMISE(needs(object(p, sizeof(int))) writes(*p) gives(returned == NULL || *returned == i))
{
	*p = i + (i < 0);
	return *p != i && i >= 0 ? p : NULL;
}

/* This is never more than 0. */
unsigned
bad_number(int i)
PROMISE(needs(1) writes() gives(returned <= 1 && (returned == 0 || i == 5)))
{
	return i > 5 && i < 6;
}

/* No value is on the other side of this, and nothing gets to the end. */
unsigned
bad_side(int i)
PROMISE(needs(i > 5 && i < 6) writes() gives(returned >= 0 || i == 5))
{
	return i;
}

/* And here nothing fails. */
int
bad_failure(int i)
PROMISE(needs(i > 0) writes() gives(returned ? i > 0 : i == 5))
{
	return i > 0;
}

int
good_sometimes(int *p, int i)
PROMISE(needs(object(p, sizeof(int))) writes(*p) gives(!returned || *p == i) gives(returned ? i >= 0 : i < 0))
{
	*p = i + (i < 0);
	return *p == i;
}

/* Proof: parts 3 */
int
good_part(const int *p, int i)
PROMISE(needs(i >= 0 && i < 4 && object(p, 4 * sizeof(int))) writes() gives(returned == p[i]))
{
	return p[i];
}

/* The last byte is behind the object. */
/* Proof: any-loads */
int
bad_load(const uint8_t *p)
PROMISE(needs(object(p, 16)) writes())
{
	return wasm_i32x4_all_true(wasm_v128_load(p + 1));
}

/* Proof: any-loads */
int
good_load(const uint8_t *p)
PROMISE(needs(object(p, 17)) writes())
{
	return wasm_i32x4_all_true(wasm_v128_load(p + 1));
}

/* A structure with a block that nobody else can see. Each call relies on the last one. */
typedef struct {
	int *p;
} Kept;
#define KEPT(say, k) say(object((k)->p, sizeof(int)))

/* Proof: trusted */
static void
open_kept(Kept *k)
PROMISE(
	needs(object(k, sizeof(Kept)))
	writes(pointer(k->p))
	KEPT(gives, k)
)
{
	(void) k;
}

static void
check_kept(const Kept *k)
PROMISE(
	needs(object(k, sizeof(Kept)))
	KEPT(needs, k)
	writes()
)
{
	(void) k;
}

/* Nothing checks what the first way out leaves behind. */
void
bad_end(Kept *k, int n)
PROMISE(needs(object(k, sizeof(Kept))) writes(pointer(k->p)))
{
	open_kept(k);
	if (!n)
		return;
	*k->p = n;
	check_kept(k);
}

void
good_end(Kept *k, int n)
PROMISE(needs(object(k, sizeof(Kept))) writes(pointer(k->p)))
{
	open_kept(k);
	if (n)
		*k->p = n;
	check_kept(k);
}

/* The opening call can itself have a proof. Neither call changes a byte, so
 * only the check on the order of calls can tell these two functions apart. */
static void
open_step(Kept *k)
PROMISE(
	needs(object(k, sizeof(Kept)))
	KEPT(needs, k)
	writes()
)
{
	(void) k;
}

static void
check_step(Kept *k)
PROMISE(
	needs(object(k, sizeof(Kept)))
	KEPT(needs, k)
	writes()
)
{
	(void) k;
}

void
good_step(Kept *k)
PROMISE(needs(object(k, sizeof(Kept))) KEPT(needs, k) writes())
{
	open_step(k);
	check_step(k);
}

void
bad_step(Kept *k, int n)
PROMISE(needs(object(k, sizeof(Kept))) KEPT(needs, k) writes())
{
	open_step(k);
	if (n)
		return;
	check_step(k);
}

/* ---- The pixels of a GIF file ----
 * lzw_decode() has to say which arguments its result belongs to. If it didn't, these functions could
 * promise the same, and so could a reader with the same mistakes. */

/* The first codes of these files have three bits, whatever the file says. */
uint32_t
bad_lzw_width(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	return lzw_decode(data, at, file, 2, out, count);
}

/* The data begins one byte later. */
uint32_t
bad_lzw_place(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	return lzw_decode(data, at < file ? at + 1 : at, file, bits, out, count);
}

/* The file ends where the data begins. */
uint32_t
bad_lzw_file(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	return lzw_decode(data, at, at, bits, out, count);
}

/* The last pixel is missing. */
uint32_t
bad_lzw_count(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	return lzw_decode(data, at, file, bits, out, count > 1 ? count - 1 : 1);
}

/* One pixel is the next one. */
uint32_t
bad_lzw_output(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	const uint32_t n = lzw_decode(data, at, file, bits, out, count);
	if (n > 1)
		out[LZW_FRONT] = out[LZW_FRONT + 1];
	return n;
}

/* The reader and the program which it is compared with have the same wrong clear code. Proof: meddles */
void
bad_lzw_clear(Lzw *z, uint8_t *out, unsigned bits, uint32_t count)
LZW_BEGINS
{
	lzw_begin(z, out, bits, count);
	z->clear = said.clear = z->clear + 1;
}

/* Both have the same wrong color for a code. Proof: meddles */
void
bad_lzw_literal(Lzw *z, uint8_t *out, unsigned bits, uint32_t count)
LZW_BEGINS
{
	lzw_begin(z, out, bits, count);
	lzw_table[1] = LZW_ENTRY(0, 1);
	said_start[1] = 0;
	said_length[1] = 1;
}

/* These numbers would be right after some steps, but there are none. Only the functions of lzw.h may write them. */
uint32_t
bad_lzw_numbers(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	Lzw z;
	lzw_says_begin(bits, count, data, file, at);
	lzw_begin(&z, out, bits, count);
	for (int i = 0; i < count; i++)
	LOOP(
		writes(i, whole(out))
		keeps(i >= 0 && i <= count && (any_source < 0 || any_source > 255 || out[any_source] == any_source))
		keeps(any_pixel < LZW_FRONT || any_pixel >= LZW_FRONT + i || out[any_pixel] == 0)
		lessens(count - i)
	)
		out[LZW_FRONT + i] = 0;
	said.source = 0;
	said.to = said.end;
	said.status = LZW_COMPLETE;
	return count;
}

/* One pixel is another one than its code says. */
int
bad_gif_indices(Gif *g, const uint8_t *data, int size)
READS_INDICES
{
	const int status = read_header(g, data, size);
	g->written = 0;
	if (status)
		return status;
	const Header *const h = &g->header;
	if (h->pixels) {
		g->written = lzw_decode(data, h->data, size, h->bits, g->indices, h->pixels);
		walk_codes();
		g->indices[GIF_FRONT] = 0;
	}
	g->position = skip_blocks(data, size, h->data);
	gif_says_color(g, data, size);
	return 0;
}

/* Each frame has the same time. Proof: separate */
int
bad_gif_delay(Gif *g, Rect last, GifFrame *frame)
DRAWS_FRAME
{
	const int status = draw_next_frame(g, last, frame);
	frame->delay = 10;
	return status;
}

uint32_t
good_lzw(const uint8_t *data, int at, int file, unsigned bits, uint8_t *out, int count)
LZW_DECODES
{
	return lzw_decode(data, at, file, bits, out, count);
}

/* The same postconditions as the row reader. A successful one-pixel
 * RGB row with filter None has to write red, including opaque alpha. */
#define PNG_RED(in, out) PROMISE( \
	needs(object(in, 4) && object(out, 4) && !(in)[0] && (in)[1] == 255 && !(in)[2] && !(in)[3]) \
	writes(bytes(out, 4)) \
	gives(returned == 1 && whichever(png_component, 4, PNG_PLAIN_VALUE(3, (in) + 1, out, png_component))) \
)

int
bad_png_no_pixel(const uint8_t *in, uint8_t *out)
PNG_RED(in, out)
{
	return 1;
}

int
good_png_red(const uint8_t *in, uint8_t *out)
PNG_RED(in, out)
{
	out[0] = in[3];
	out[1] = in[2];
	out[2] = in[1];
	out[3] = 255;
	return 1;
}

/* A slot for a one-pixel row has four bytes and 16 bytes of slack.
 * The only new slot is the second. The first is still waiting. */
#define PNG_SECOND(p) PROMISE( \
	needs(object(p, 40)) writes(whole(p)) \
	gives(PNG_KEEPS_BYTE(p, 40, PNG_IN_RANGE(png_held, 20u, 20u), before)) \
)

void
bad_png_overwrite_live(uint8_t *p)
PNG_SECOND(p)
{
	p[0] = 0;
	p[20] = 0;
}

void
good_png_keep_live(uint8_t *p)
PNG_SECOND(p)
{
	p[20] = 0;
	p[35] = 255;
}

typedef struct {
	unsigned row, left, stride, y, waiting, again;
} PngCounts;

#define PNG_COUNT_ONE(r) PROMISE( \
	needs(object(r, sizeof(PngCounts)) && !(r)->row && (r)->stride == 4 && (r)->left == 4) \
	writes((r)->row, (r)->left, (r)->waiting, (r)->y, (r)->again) \
	gives(PNG_PROCESSED(r, before)) \
)

/* Proof: products */
void
bad_png_no_y(PngCounts *r)
PNG_COUNT_ONE(r)
{
	r->row += r->stride;
	r->left -= r->stride;
	r->waiting++;
}

/* A copy advances y too, but leaves the pending slots alone.
 * Proof: products */
void
good_png_y(PngCounts *r, int copy)
PNG_COUNT_ONE(r)
{
	r->row += r->stride;
	r->left -= r->stride;
	r->y++;
	if (copy)
		r->again++;
	else
		r->waiting++;
}

/* Two one-pixel rows have different addresses. Having the correct
 * offset for the last row does not by itself imply the right pitch. */
#define PNG_TWO_HIGH(r) PROMISE( \
	needs(object(r, sizeof(PngReader)) && (r)->full_w == 1 && (r)->full_h == 2 && (r)->last == 4) \
	needs(!(r)->ring && !(r)->resizing && !(r)->interlaced) \
	writes((r)->pixel_stride) gives(PNG_PLACES(r)) \
)

/* Proof: products */
void
bad_png_zero_pitch(PngReader *r)
PNG_TWO_HIGH(r)
{
	r->pixel_stride = 0;
}

/* Proof: products */
void
good_png_pitch(PngReader *r)
PNG_TWO_HIGH(r)
{
	r->pixel_stride = 4;
}

/* At height three, both even rows have to be available after the
 * earlier passes, including the one below the last odd row. */
#define PNG_EVEN_ROWS(r) PROMISE( \
	needs(object(r, sizeof(PngReader)) && (r)->full_w == 1 && (r)->full_h == 3) \
	needs((r)->ring == 1 && (r)->resizing && (r)->interlaced && (r)->pixel_stride == 20 && (r)->last == 140) \
	writes((r)->canvas_last) gives(PNG_PLACES(r)) \
)

/* Proof: products */
void
bad_png_even_tail(PngReader *r)
PNG_EVEN_ROWS(r)
{
	r->canvas_last = 0;
}

/* Proof: products */
void
good_png_even_tail(PngReader *r)
PNG_EVEN_ROWS(r)
{
	r->canvas_last = 4;
}

/* A possible current batch need not have room for the next call.
 * Zero means that a drain has to come first. */
#define PNG_RESERVE(r) PROMISE( \
	needs(object(r, sizeof(PngReader)) && (r)->ring && PNG_WAITING(r)) \
	writes() gives(!returned || PNG_ROOM_FOR(r, returned)) \
)

int
bad_png_full_ring(const PngReader *r)
PNG_RESERVE(r)
{
	return r->newest == 7 && r->waiting == 1 && !r->again;
}

int
bad_png_last_pair(const PngReader *r)
PNG_RESERVE(r)
{
	return r->newest == 6 && r->waiting == 1 && r->direct && !r->again ? 2 : 0;
}

int
bad_png_last_four(const PngReader *r)
PROMISE(
	needs(object(r, sizeof(PngReader)) && r->ring && PNG_WAITING(r))
	writes() gives(!returned || PNG_ROOM_FOR_FOUR(r))
)
{
	return r->newest == 4 && r->waiting == 1 && r->direct && !r->again;
}

int
bad_png_undelivered_copy(const PngReader *r)
PNG_RESERVE(r)
{
	return !r->waiting && r->again;
}

int
good_png_reserve(const PngReader *r, int pair)
PNG_RESERVE(r)
{
	const int two = pair && r->direct;
	if (r->again || (r->waiting && r->newest + two >= 7))
		return 0;
	return 1 + two;
}

/* The end of the window moves by some bytes to the front. Everything that is
 * still there has to be the same, wherever a row was split. */
anything(png_saved);
#define PNG_SLIDE(p, n, by) PROMISE( \
	needs((n) >= 2 && (n) <= 1 << 19 && (by) >= 1 && (by) <= 1 << 19 && object(p, (n) + (by))) \
	writes(whole(p)) \
	gives(PNG_RETAINED(p, (uint32_t) png_saved, (n) + (by), n, before((p)[(uint32_t) png_saved]))) \
)

/* Proof: z3 */
void
bad_png_no_move(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	(void) p;
}

/* Proof: z3 */
void
bad_png_first_byte(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	memmove(p, p + by, n);
	p[0] ^= 1;
}

/* Proof: z3 */
void
bad_png_last_byte(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	memmove(p, p + by, n);
	p[n - 1] ^= 1;
}

/* Proof: z3 */
void
bad_png_short_move(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	memmove(p, p + by, n - 1);
}

/* Proof: z3 */
void
bad_png_far_move(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	memmove(p, p + by + 1, n - 1);
}

/* Proof: z3 */
void
good_png_slide(uint8_t *p, size_t n, size_t by)
PNG_SLIDE(p, n, by)
{
	memmove(p, p + by, n);
}

/* ---- Conditions in lists of changes ---- */

static int one_of[6];
/* One condition decides about all that this loop writes, also about its own number. */
void
good_condition(int n, int all)
PROMISE(needs(n >= 0) writes(all: one_of))
{
	for (int i = 0; i < n; i++)
	LOOP(
		writes(i; all: one_of[0], one_of[1], one_of[2], one_of[3], one_of[4], one_of[5])
		keeps(i >= 0 && i <= n)
		lessens(n - i)
	)
		if (all)
			one_of[i % 6] = i;
}

/* ---- Closed facts ---- */

static int half, held[64];
#ifdef CLOSED_TABLES
static _Bool held_say;
#endif
#define HELD_RIGHT CLOSED(held_say, whichever(k, 64, held[k] < 4))

void
good_holding(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(half HIDDEN(held) ALSO(held_say)) gives(HELD_RIGHT))
{
	held[i] = 3;
}

/* Proof: closed-tables */
void
good_closed(int i)
PROMISE(needs(i >= 0 && i < 63 && HELD_RIGHT) writes(half HIDDEN(held) ALSO(held_say)) gives(HELD_RIGHT))
{
	good_holding(i);
	good_holding(i + 1);
}

/* Setting a flag can't take the place of proving its condition. Proof: closed-tables */
void
bad_closed_flag(void)
PROMISE(writes(half ALSO(held_say)) gives(HELD_RIGHT))
{
#ifdef CLOSED_TABLES
	held_say = 1;
#endif
}

typedef struct { int n, other; _Bool ready, seal; int *data; } Box;
#define BOX_RIGHT(p) CLOSED((p)->ready, (p)->n == 0)

/* Proof: closed-tables */
void
good_closed_box(Box *p)
PROMISE(needs(object(p, sizeof(Box)) && BOX_RIGHT(p)) writes(p->other) gives(BOX_RIGHT(p)))
{
	p->other = 5;
}

/* Proof: closed-tables */
void
bad_closed_box(Box *p)
PROMISE(needs(object(p, sizeof(Box)) && BOX_RIGHT(p)) writes(p->n) gives(BOX_RIGHT(p)))
{
	int *q = &p->n;
	*q = 1;
}

/* Proof: closed-tables */
void
bad_closed_box_flag(Box *p)
PROMISE(needs(object(p, sizeof(Box))) writes(p->ready) gives(BOX_RIGHT(p)))
{
	p->ready = 1;
}

/* Passing the address of the box does not read its private block. */
#ifdef CLOSED_TABLES
#define BOX_DATA(p)
#else
#define BOX_DATA(p) needs(object((p)->data, sizeof(int)))
#endif
void
good_fill_box(Box *p)
PROMISE(needs(object(p, sizeof(Box))) BOX_DATA(p) writes(p->n, p->ready HIDDEN(*p->data)) gives(BOX_RIGHT(p)))
{
	*p->data = 0;
	p->n = 0;
}

/* Proof: closed-tables */
void
good_pass_box(Box *p)
PROMISE(needs(object(p, sizeof(Box))) BOX_DATA(p) writes(p->n, p->ready HIDDEN(*p->data)) gives(BOX_RIGHT(p)))
{
	good_fill_box(p);
}

/* A copy of the whole structure may reveal the private pointer. Proof: closed-tables */
void
bad_pass_box_copy(Box *p)
PROMISE(needs(object(p, sizeof(Box))) BOX_DATA(p) writes(p->n, p->ready HIDDEN(*p->data)) gives(BOX_RIGHT(p)))
{
	good_fill_box(p);
	Box copy = *p;
	(void) copy;
}

/* Proof: closed-tables */
void
bad_pass_box_read(Box *p)
PROMISE(needs(object(p, sizeof(Box))) BOX_DATA(p) writes(p->n, p->ready HIDDEN(*p->data)) gives(BOX_RIGHT(p)))
{
	good_fill_box(p);
	(void) p->data;
}

/* The flag can stand for a fact about something else. Proof: closed-tables */
void
bad_closed_whole_box(Box *p)
PROMISE(needs(object(p, sizeof(Box))) writes(*p) gives(CLOSED(p->seal, half == 3)))
{
	*p = (Box) { .seal = 1 };
}

/* What decides whether a function changes something stays the same. */
void
good_counting(void)
PROMISE(writes(held[0] == 1: half))
{
	if (held[0] == 1)
		half = 1;
}

/* Proof: closed-tables */
void
good_closed_condition(void)
PROMISE(needs(HELD_RIGHT) writes(half) gives(HELD_RIGHT))
{
	good_counting();
}

void
good_spoiling(int i)
PROMISE(needs(i >= 0 && i < 64) writes(half HIDDEN(held)))
{
	held[i] = 4;
}

/* The list of changes above doesn't say that this isn't true any more.
 * Proof: closed-tables */
void
bad_closed(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(half HIDDEN(held) ALSO(held_say)) gives(HELD_RIGHT))
{
	good_spoiling(i);
}

/* A change by the function itself is as bad as one by another. Proof: closed-tables */
void
bad_closed_itself(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(whole(held)) gives(HELD_RIGHT))
{
	held[i] = 4;
}

/* The same through a pointer. Proof: closed-tables */
void
bad_closed_pointer(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(whole(held)) gives(HELD_RIGHT))
{
	int *const all = held, *const one = &all[i];
	*one = 4;
}

INLINE void
set_four(int *list, int i)
{
	int *const all = list;
	all[i] = 4;
}

/* The same by a function without a promise. Proof: closed-tables */
void
bad_closed_inside(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(whole(held)) gives(HELD_RIGHT))
{
	set_four(held, i);
}

/* These changes have nothing to do with the list. Proof: closed-tables */
void
good_closed_itself(int i)
PROMISE(needs(i >= 0 && i < 64 && HELD_RIGHT) writes(half, whole(held)) gives(HELD_RIGHT))
{
	const int *const one = &held[i];
	half = *one;
}

/* It would still have the number from before.
 * Proof: closed-tables */
int
bad_hidden(int i)
PROMISE(needs(i >= 0 && i < 64 && held[0] == 1) writes(half HIDDEN(held)) gives(returned == 1))
{
	good_spoiling(i);
	return held[0];
}

/* ---- What only some proofs see ---- */

/* With "open-steps", promises say what tables contain. For others, that is only this name. */
#ifdef OPEN_STEPS
#define THREES(list) ((list)[0] == 3 && (list)[1] == 3)
#else
extern const int only_with_open_steps;
#define THREES(list) only_with_open_steps
#endif

/* Proof: open-steps */
void
good_threes(int *list)
PROMISE(needs(object(list, 2 * sizeof(int))) writes(whole(list)) gives(THREES(list)))
{
	list[0] = list[1] = 3;
}

/* A caller doesn't have to know it. */
void
good_less_known(int *list)
PROMISE(needs(object(list, 2 * sizeof(int))) writes(whole(list)))
{
	good_threes(list);
}

/* Then it can't promise it, either. */
void
bad_less_known(int *list)
PROMISE(needs(object(list, 2 * sizeof(int))) writes(whole(list)) gives(list[0] == 3))
{
	good_threes(list);
}

/* This isn't a promise which this proof can see. */
void
bad_unseen(int *list)
PROMISE(needs(object(list, 2 * sizeof(int))) writes(whole(list)) gives(THREES(list)))
{
	list[0] = list[1] = 4;
}

/* With "own-tables", a function that fills a table promises that this is all of its object. */
#ifdef OWN_TABLES
#define FILLED(list) whole(list)
#define OWN_LIST(list) (__CPROVER_POINTER_OFFSET(list) == 0 && __CPROVER_OBJECT_SIZE(list) == 2 * sizeof(int))
#else
#define FILLED(list) bytes(list, 2 * sizeof(int))
#define OWN_LIST(list) 1
#endif

/* Proof: own-tables */
void
good_own_table(int *list)
PROMISE(needs(object(list, 2 * sizeof(int)) && OWN_LIST(list)) writes(FILLED(list)))
{
	list[0] = list[1] = 3;
}

/* So nobody can take it for a part of a larger one. Proof: own-tables */
int
bad_own_table(int *list)
PROMISE(needs(object(list, 4 * sizeof(int)) && list[2] == 1) writes(whole(list)) gives(returned == 1))
{
	good_own_table(list);
	return list[2];
}

/* Without the option, it can. */
int
good_part_of_table(int *list)
PROMISE(needs(object(list, 4 * sizeof(int)) && list[2] == 1) writes(whole(list)) gives(returned == 1))
{
	good_own_table(list);
	return list[2];
}

/* ---- Facts about any table ---- */

#ifdef ANY_TABLES
_Bool __CPROVER_uninterpreted_list_right(const int *list);
#define LIST_RIGHT __CPROVER_uninterpreted_list_right
#else
#define LIST_RIGHT(list) whichever(k, 64, (list)[k] < 4)
#endif

/* Proof: any-tables */
int
good_any_list(const int *list, int i)
PROMISE(needs(object(list, 64 * sizeof(int)) && i >= 0 && i < 64 && LIST_RIGHT(list)) writes() gives(LIST_RIGHT(list)))
{
	return list[i];
}

static int chosen_list, lists[2][64];
/* The same fact about the same address, only that this has another name now. Proof: any-tables */
void
good_any_choice(int i)
PROMISE(needs(i >= 0 && i < 2 && LIST_RIGHT(lists[i])) writes(chosen_list) gives(LIST_RIGHT(lists[chosen_list & 1])))
{
	chosen_list = i;
}

/* This isn't about the same address. Proof: any-tables */
void
bad_any_choice(int i)
PROMISE(needs(i >= 0 && i < 2 && LIST_RIGHT(lists[i])) writes(chosen_list) gives(LIST_RIGHT(lists[chosen_list & 1])))
{
	chosen_list = 1 - i;
}

/* The fact would only depend on the address, which is still the same.
 * Proof: any-tables */
void
bad_any_choice_changed(int i)
PROMISE(needs(i >= 0 && i < 2 && LIST_RIGHT(lists[i])) writes(lists[i][0]) gives(LIST_RIGHT(lists[i])))
{
	lists[i][0] = 4;
}

typedef struct {
	int first, list[64], last;
} WithList;

/* The list is between the first and the last member that this writes. Proof: any-tables */
void
bad_any_member(WithList *w)
PROMISE(needs(object(w, sizeof(*w)) && LIST_RIGHT(w->list)) writes(FIELDS(w, first, last)) gives(LIST_RIGHT(w->list)))
{
	w->list[0] = 4;
}

/* The list is a part of the structure, so whole() means all of that. Proof: any-tables */
void
bad_any_whole(WithList *w)
PROMISE(needs(object(w, sizeof(*w)) && LIST_RIGHT(w->list)) writes(whole(&w->first)) gives(LIST_RIGHT(w->list)))
{
	w->list[0] = 4;
}

typedef struct {
	int begin[2], list[64];
	union {
		int same, others[64];
	};
} WithLists;

/* So many bytes are more than the first array has. Proof: any-tables */
void
bad_any_behind(WithLists *w, int n)
PROMISE(needs(object(w, sizeof(*w)) && n == 3 * sizeof(int) && LIST_RIGHT(w->list)) writes(bytes(w->begin, n)) gives(LIST_RIGHT(w->list)))
{
	w->list[0] = 4;
}

/* This is also the first number of the list. Proof: any-tables */
void
bad_any_union(WithLists *w)
PROMISE(needs(object(w, sizeof(*w)) && LIST_RIGHT(w->others)) writes(w->same) gives(LIST_RIGHT(w->others)))
{
	w->same = 4;
}

/* These bytes are only those of the first array. Proof: any-tables */
void
good_any_array(WithLists *w)
PROMISE(needs(object(w, sizeof(*w)) && LIST_RIGHT(w->list)) writes(bytes(w->begin, sizeof(w->begin))) gives(LIST_RIGHT(w->list)))
{
	w->begin[1] = 4;
}

/* The first member is no part of the list. Proof: any-tables */
void
good_any_member(WithList *w)
PROMISE(needs(object(w, sizeof(*w)) && LIST_RIGHT(w->list)) writes(FIELDS(w, first, first)) gives(LIST_RIGHT(w->list)))
{
	w->first = 4;
}

/* The fact would only depend on the address, which is still the same.
 * Proof: any-tables */
void
bad_any_list(int *list)
PROMISE(needs(object(list, 64 * sizeof(int)) && LIST_RIGHT(list)) writes(whole(list)) gives(LIST_RIGHT(list)))
{
	list[0] = 4;
}

/* It has 32 bits as well, like in WebAssembly. */
size_t
good_most_size(size_t n)
PROMISE(writes() gives(returned == SIZE_MAX && n <= SIZE_MAX))
{
	return SIZE_MAX;
}
