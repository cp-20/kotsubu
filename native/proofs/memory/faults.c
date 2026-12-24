/* prove.py has to find what is wrong in the functions whose names begin with
 * bad, before it proves anything else. The other ones are right. */
#include "contracts.h"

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

/* Nothing satisfies this. */
int
bad_needs(int n)
PROMISE(needs(n > 1 && n < 1))
{
	return table[n];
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
