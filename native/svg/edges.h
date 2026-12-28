/* The lines of an outline which are drawn later, one band of rows after the other */
#pragma once
#include "../contracts.h"
#include <stddef.h>
#include <stdlib.h>

/* A line, in places */
typedef struct {
	int x, y, x2, y2;
} Edge;

typedef struct {
	Edge *edges;
	int count, room;
	int lost;                   /* There wasn't room for all of them. */
} Edges;

enum {
	MOST_EDGES = 1 << 17,
	FAR = 1 << 28,              /* No place is further away from the origin. */
};

/* In promises: only the functions of this file change these lines and look at their memory, so only edges.c knows about it. Each of
 * them needs and gives EDGES(). Everybody else passes the lines on. */
#define NEAR(v) ((v) >= -FAR && (v) <= FAR)
#define EDGE_NEAR(e) (NEAR((e).x) && NEAR((e).y) && NEAR((e).x2) && NEAR((e).y2))
#ifdef INSIDE_EDGES
anything(any_edge);
#define EDGES_NUMBERS(k) ((k)->count >= 0 && (k)->count <= (k)->room && (k)->room >= 0 && (k)->room <= MOST_EDGES)
#define EDGES_BYTES(k) (sizeof(Edge) * (size_t) (k)->room)
#define EDGES_NEAR(k) whichever(any_edge, (k)->count, EDGE_NEAR((k)->edges[any_edge]))
#define EDGES(k) (EDGES_NUMBERS(k) && growing((k)->edges, (k)->room, EDGES_BYTES(k)) && EDGES_NEAR(k))
/* The same afterwards, if the memory can be another one, or if it stays */
#define EDGES_AGAIN(k) (EDGES_NUMBERS(k) && renewed((k)->edges, (k)->room, EDGES_BYTES(k)) && EDGES_NEAR(k))
#define EDGES_STILL(k) (EDGES_NUMBERS(k) && EDGES_NEAR(k))
#define ONLY_EDGES(k) (k)->room > 0: whole((k)->edges)
#define ALSO_EDGES(k) ; ONLY_EDGES(k)
#define EDGES_FREED(k) frees((k)->edges)
#define THIS_EDGE(i) needs(choose(any_edge, i))
#else
#define EDGES(k) 1
#define EDGES_AGAIN(k) 1
#define EDGES_STILL(k) 1
#define ONLY_EDGES(k)
#define ALSO_EDGES(k)
#define EDGES_FREED(k)
#define THIS_EDGE(i)
#endif

/* Make room for more lines. Returns whether there is some. */
static int
more_edges(Edges *k)
{
	const int room = k->room ? 2 * k->room : 1 << 10;
	Edge *const edges = room <= MOST_EDGES ? realloc(k->edges, sizeof(Edge) * (size_t) room) : NULL;
	if (!edges)
		return 0;
	k->edges = edges;
	k->room = room;
	return 1;
}

/* Keep one more line. */
static inline void
add_edge(Edges *k, Edge e)
PROMISE(
	needs(object(k, sizeof(Edges)) && EDGES(k) && EDGE_NEAR(e))
	writes(k->count, k->room, k->lost, pointer(k->edges), heap ALSO_EDGES(k))
	EDGES_FREED(k)
	gives(EDGES_AGAIN(k))
)
{
	if (k->count >= k->room && !more_edges(k)) {
		k->lost = 1;
		return;
	}
	k->edges[k->count++] = e;
}

/* The line with this number. Proof: choose */
static inline Edge
edge_at(const Edges *k, int i)
PROMISE(
	needs(object(k, sizeof(Edges)) && EDGES(k) && i >= 0 && i < k->count)
	THIS_EDGE(i)
	writes()
	gives(EDGE_NEAR(returned))
)
{
	return k->edges[i];
}

/* Put another line there. */
static inline void
put_edge(Edges *k, int i, Edge e)
PROMISE(
	needs(object(k, sizeof(Edges)) && EDGES(k) && i >= 0 && i < k->count && EDGE_NEAR(e))
	writes(ONLY_EDGES(k))
	gives(EDGES_STILL(k))
)
{
	k->edges[i] = e;
}

/* Only the first n lines stay. */
static inline void
first_edges(Edges *k, int n)
PROMISE(
	needs(object(k, sizeof(Edges)) && EDGES(k) && n >= 0 && (n == 0 || n <= k->count))
	writes(k->count)
	gives(k->count == n && EDGES_STILL(k))
)
{
	k->count = n;
}

/* Only the memory goes, so a new brush has to follow. */
static inline void
free_edges(Edges *k)
PROMISE(
	needs(object(k, sizeof(Edges)) && EDGES(k))
	writes(heap)
	EDGES_FREED(k)
)
{
	free(k->edges);
}
