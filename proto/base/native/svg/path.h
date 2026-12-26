/* Read the steps of an outline from the `d` attribute of a path. */
#pragma once
#include "values.h"

enum { PATH_ERROR = -1, PATH_END, PATH_MOVE, PATH_LINE, PATH_QUAD, PATH_CUBIC, PATH_CLOSE };

typedef struct {
	Text text;
	int command;               /* the letter in front of the last numbers, or 0 */
	/* The letter of the last step in lower case, without the difference
	 * between smooth curves and others */
	int last;
	Point start, now;          /* of this subpath, and the end of the last step */
	Point control;             /* the last one of the last curve */
	/* The rest of an arc: how many curves, the start on the unit circle, the
	 * turn from there to the next end, how far the controls are away from the
	 * ends, and from the unit circle to the ellipse */
	int pieces;
	Point from, step;
	double reach;
	Transform ellipse;
	Point to;
} Path;

/* What a proof has to know about it */
#define PATH(p) (object(p, sizeof(Path)) && (p)->text.length <= MOST_TEXT && (p)->text.at <= (p)->text.length && \
	object((p)->text.data, (p)->text.length) && (p)->pieces >= 0 && (p)->pieces <= 8)
#define PATH_STATE(p) (p)->text.at, (p)->command, (p)->last, (p)->start, (p)->now, (p)->control, \
	(p)->pieces, (p)->from, (p)->step, (p)->reach, (p)->ellipse, (p)->to

/* Returns the kind of the next step. to[] gets its controls, if there are
 * some, and then its end. A step after PATH_CLOSE which isn't a PATH_MOVE
 * goes on from the start of the last subpath. */
int path_step(Path *p, Point to[3])
PROMISE(
	needs(PATH(p) && object(to, 3 * sizeof(Point)))
	writes(PATH_STATE(p), whole(to))
	gives(p->text.at >= before(p->text.at) && p->text.at <= p->text.length && p->pieces >= 0 && p->pieces <= 8)
	/* It ends: each step reads something, or continues an arc. */
	gives(returned >= PATH_ERROR && returned <= PATH_CLOSE)
	gives(returned <= PATH_END || p->text.at > before(p->text.at) || p->pieces < before(p->pieces))
);
