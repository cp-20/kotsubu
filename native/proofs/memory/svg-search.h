/* ASCII matching for the two SVG style words. Both start with
 * three lower case letters and fit in fourteen bytes. */
#pragma once

#ifdef VALUES
#define SVG_FOLDED(x) ((x) >= 'A' && (x) <= 'Z' ? (x) + ('a' - 'A') : (x))
#define SVG_SAME(a, b, n, k) ((k) >= (n) || SVG_FOLDED((a)[k]) == SVG_FOLDED((b)[k]))
#define SVG_LETTERS(a, b, n) ( \
	SVG_SAME(a, b, n, 0) && SVG_SAME(a, b, n, 1) && \
	SVG_SAME(a, b, n, 2) && SVG_SAME(a, b, n, 3) && \
	SVG_SAME(a, b, n, 4) && SVG_SAME(a, b, n, 5) && \
	SVG_SAME(a, b, n, 6) && SVG_SAME(a, b, n, 7) && \
	SVG_SAME(a, b, n, 8) && SVG_SAME(a, b, n, 9) && \
	SVG_SAME(a, b, n, 10) && SVG_SAME(a, b, n, 11) && \
	SVG_SAME(a, b, n, 12) && SVG_SAME(a, b, n, 13))
#define SVG_COMPARED(a, b, n) gives((n) > 14 || returned == SVG_LETTERS(a, b, n))
#define SVG_COMPARE(a, b, n, i) keeps((n) > 14 || SVG_LETTERS(a, b, i))

/* An arbitrary occurrence must be found. On success the search also
 * supplies the position of a complete word. Nothing here presumes
 * that the text parses as a style sheet. */
anything(svg_start);
static size_t svg_where;
#define SVG_INITIAL(c) ((c) >= 'a' && (c) <= 'z')
#define SVG_NAME(w, n) ((n) <= 14 && SVG_INITIAL((w)[0]) && SVG_INITIAL((w)[1]) && SVG_INITIAL((w)[2]))
#define SVG_HAS(d, w, n, j) ((j) <= (d)->length && (n) <= (d)->length - (j) && SVG_LETTERS((d)->text + (j), w, n))
#define SVG_NEEDED(d, w, n) (SVG_NAME(w, n) && SVG_HAS(d, w, n, (unsigned) svg_start))
#define SVG_RESULT(d, w, n) (returned ? ((n) > 14 || SVG_HAS(d, w, n, svg_where)) : !SVG_NEEDED(d, w, n))
#define SVG_WROTE svg_where
#define SVG_ANSWER , svg_where
#define SVG_THERE(j) svg_where = (j);
#define SVG_REPORT(d, w, n) gives(SVG_RESULT(d, w, n))
#define SVG_FIRST(d, slot, name) gives(before(slot) >= 0 || SVG_RESULT(d, name, sizeof(name) - 1))
#define SVG_SEARCH(i) keeps(!SVG_NEEDED(d, word, n) || (unsigned) svg_start >= (i))
#define SVG_TAKES(i) (SVG_NEEDED(d, word, n) && (unsigned) svg_start >= (i) && (unsigned) svg_start - (i) < 16)
#define SVG_SIXTEEN(i) keeps(!SVG_TAKES(i) || same.b[(unsigned) svg_start - (i)] == 255)
#define SVG_MORE(i) keeps(!SVG_TAKES(i) || (places >> ((unsigned) svg_start - (i)) & 1))
#else
#define SVG_COMPARED(a, b, n)
#define SVG_COMPARE(a, b, n, i)
#define SVG_WROTE
#define SVG_ANSWER
#define SVG_THERE(j)
#define SVG_REPORT(d, w, n)
#define SVG_FIRST(d, slot, name)
#define SVG_SEARCH(i)
#define SVG_SIXTEEN(i)
#define SVG_MORE(i)
#endif
