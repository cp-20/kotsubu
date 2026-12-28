/* The compiler gets nothing from here. This is where the proofs of edges.h know what belongs to the lines, so it only names all of
 * its functions. */
#define INSIDE_EDGES
#include "edges.h"

const void *const functions_of_edges[] = { (const void *) add_edge, (const void *) edge_at, (const void *) put_edge, (const void *) first_edges, (const void *) free_edges };
