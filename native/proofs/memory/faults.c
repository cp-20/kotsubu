/* prove.mjs has to find what is wrong in the functions whose names begin with
 * bad, before it proves anything else. The other ones are right. */
#include <wasm_simd128.h>
#include "contracts.h"
#include "lines.h"
#include "png-progress.h"
#include "png-reader.h"

static const int table[4] = { 1, 2, 3, 4 };
static int state;
int unknown(int n);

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
	return 1;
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

/* A split RGB row. Its filter and red sample have arrived at n+1
 * and n+2, and a slide by three must keep both for the next part. */
#define PNG_SPLIT(p, n) PROMISE( \
	needs((n) >= 32768 && (n) < (1u << 19) && object(p, (n) + 3)) \
	needs((p)[(n) - 2] == 1 && !(p)[(n) - 1] && !(p)[(n) + 1] && (p)[(n) + 2] == 255) \
	writes(whole(p)) gives(PNG_RETAINED(p, (n) + 3, n, before)) \
)

/* Proof: z3 */
void
bad_png_no_move(uint8_t *p, size_t n)
PNG_SPLIT(p, n)
{
	(void) p;
}

/* Proof: z3 */
void
bad_png_short_move(uint8_t *p, size_t n)
PNG_SPLIT(p, n)
{
	memmove(p, p + 3, n - 1);
}

/* Proof: z3 */
void
good_png_split(uint8_t *p, size_t n)
PNG_SPLIT(p, n)
{
	memmove(p, p + 3, n);
}
