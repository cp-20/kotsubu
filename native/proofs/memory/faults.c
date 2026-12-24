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
