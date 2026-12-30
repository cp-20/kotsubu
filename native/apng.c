/* Animated PNG files. Each frame has a rectangle with the same kind of pixels
 * as a still picture, so it becomes a PNG file of its own for the usual
 * readers. See https://www.w3.org/TR/png-3/#apng-frame-based-animation */
#include "animation.h"
#include <stdlib.h>
#include <string.h>
#include "codec.h"
#include "drawn.h"
#include "over.h"
#include "planned.h"
#include "png-chunks.h"
#include "png-reader.h"
#ifdef CBMC
#include "proofs/memory/apng-copy.h"
#endif

/* Chunks which every frame needs, unless there is a profile for all of them. That one
 * replaces the gamma value, too. */
static const uint32_t kinds[KEPT] = { ICCP, GAMA, SRGB, PLTE, TRNS };
/* The start of a file, and one without any data */
enum { HEADER = APNG_START, EMPTY_FILE = HEADER + EMPTY_CHUNK + EMPTY_CHUNK };
/* What happens to a frame at its end */
enum { KEEP, BACKGROUND, PREVIOUS };

/* What a proof has to know about the file, and about the canvas with the
 * rectangle of the last frame */
#define SOURCE(a) (object(a, sizeof(Animation)) && (a)->size >= 8 && (a)->size <= MOST_FILE && object((a)->data, (a)->size) && \
	(a)->png.at <= (a)->size && (a)->png.front <= (a)->size && APNG_WALKED(a))
#define CANVAS(a) (object(a, sizeof(Animation)) && ANIMATION_CANVAS(a) && IN_CANVAS((a)->last, (a)->w, (a)->h))
#define FITS(a, r) IN_CANVAS(r, (a)->w, (a)->h)

/* ---- Chunks ---- */

typedef struct {
	uint32_t type, n;
	size_t at;                   /* of its data */
} Chunk;

/* In promises: the walk of the proofs goes on with this chunk, unless it has already been at the end. */
#define STAYS_ENDED(a) (!before((a)->png.walk.ended) || (a)->png.walk.ended)
#define PASSES(a, c) ((c)->type == IEND ? (a)->png.walk.ended : !(a)->png.walk.ended && \
	(a)->png.walk.frames == before((a)->png.walk.frames) + ((c)->type == FCTL ? 1u : 0u) && \
	(a)->png.walk.frame == ((c)->type == FCTL ? (c)->at - 8 : before((a)->png.walk.frame)) && \
	(a)->png.walk.control == ((c)->type == ACTL ? (c)->at - 8 : before((a)->png.walk.control)))

/* Read the next chunk. Returns whether there is one. */
static int
next_chunk(Animation *a, Chunk *c)
PROMISE(
	needs(SOURCE(a) && object(c, sizeof(Chunk)))
	writes(a->png.at, a->png.walk, *c)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size && APNG_WALKED(a))
	gives(STAYS_ENDED(a) && (!returned || before(a->png.walk.ended) || PASSES(a, c)))
	gives(!returned || (c->at == before(a->png.at) + 8 && c->at <= a->size && c->n <= a->size - c->at && a->png.at == c->at + c->n + 4))
	gives(returned || a->png.walk.ended)
	gives(returned || before(a->png.at) + 12 > a->size ||
		APNG_FOUR(a->data, before(a->png.at)) > a->size - before(a->png.at) - 12)
	gives(!a->png.walk.ended || a->png.walk.frames == before(a->png.walk.frames))
	gives(!returned || (before(a->png.at) + 12 <= a->size && c->n == APNG_FOUR(a->data, before(a->png.at)) &&
		c->type == APNG_FOUR(a->data, before(a->png.at) + 4)))
)
{
	const size_t at = a->png.at, size = chunk_size(a->data, a->size, at);
	only_proof(a->png.walk = apng_says_chunk(a->png.walk, a->data, a->size);)
	if (!size)
		return 0;
	*c = (Chunk) { chunk_type(a->data + at), size - EMPTY_CHUNK, at + 8 };
	a->png.at += size;
	return 1;
}

static int
read_control(Animation *a, const Chunk *c)
PROMISE(
	needs(SOURCE(a) && object(c, sizeof(Chunk)) && c->at >= 8 && c->at <= a->size && c->n <= a->size - c->at)
	writes(a->frames, a->plays)
	gives(!returned || a->frames >= 1)
)
{
	const uint32_t frames = c->n == 8 ? big32(a->data + c->at) : 0;
	if (!frames)
		return 0;
	/* No limit is as high as this. */
	a->frames = frames < 1 << 30 ? frames : 1 << 30;
	a->plays = big32(a->data + c->at + 4);
	only_proof(__CPROVER_assert(apng_says_frames(a->data, c->at - 8, a->frames), "the file has so many frames");)
	return 1;
}

/* Read everything in front of the first image data. All frames need it, also what
 * stands behind the first frame control. */
static int
read_start(Animation *a, uint32_t *w, uint32_t *h)
PROMISE(
	needs(SOURCE(a) && object(w, sizeof(*w)) && object(h, sizeof(*h)))
	writes(a->png.at, a->png.walk, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), a->frames, a->plays, *w, *h)
	gives(!returned || (a->size >= HEADER && a->png.at <= a->size && a->png.front <= a->size && a->frames >= 1))
	gives(!returned || (APNG_WALKED(a) && APNG_NEW(a)))
)
{
	Chunk c;
	size_t control = 0;
	a->png.at = 8;
	a->png.front = 0;
	a->frames = 0;
	/* Where the walk of the proofs was in front of the first frame, and the chunk that a->frames comes from */
	only_proof(ApngWalk first = apng_says_begin();)
	only_proof(uint32_t said = 0;)
	only_proof(uint32_t shared = 0;)
	only_proof(a->png.walk = first;)
	if (!next_chunk(a, &c) || c.type != IHDR || c.n != 13)
		return 0;
	*w = big32(a->data + c.at);
	*h = big32(a->data + c.at + 4);
	only_proof(__CPROVER_assert(apng_says_canvas(a->data, *w, *h), "the canvas has the right size");)
	for (;;)
	LOOP(
		writes(c, control, first, said, shared, a->png.at, a->png.walk, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), a->frames, a->plays)
		keeps(a->png.at >= HEADER && a->png.at <= a->size && control <= a->size && a->png.front <= shared && shared <= a->png.at)
		keeps(APNG_WALKED(a) && a->frames >= 0)
		keeps(control ? first.ended || (!first.frames && first.at == control) : APNG_NEW(a))
		keeps(a->png.walk.ended || said == a->png.walk.control)
		lessens(a->size - a->png.at)
	)
	{
		const size_t at = a->png.at;
		only_proof(const ApngWalk here = a->png.walk;)
		if (!next_chunk(a, &c))
			return 0;
		if (c.type == ACTL && !read_control(a, &c))
			return 0;
		only_proof(said = c.type == ACTL ? c.at - 8 : said;)
		only_proof(shared += APNG_SHARED(c.type, c.n);)
		int i = 0;
		while (i < KEPT && kinds[i] != c.type)
		COUNTS(i, KEPT)
			i++;
		if (i < KEPT) {
			a->png.kept[i] = at;
			a->png.front += a->png.at - at;
			only_proof(__CPROVER_assert(APNG_SHARED(c.type, c.n) == a->png.at - at, "a shared chunk contributes no image data");)
		}
		if (c.type == FCTL && !control) {
			control = at;
			only_proof(first = here;)
		}
		/* If there is no control, this is a still picture and not a frame. */
		if (c.type == IDAT) {
			a->png.at = control ? control : at;
			only_proof(__CPROVER_assert(a->png.front <= shared, "the shared chunks fit beside the image data");)
			only_proof(__CPROVER_assert(a->png.walk.ended || said == a->png.walk.control, "the number of frames is that of the last acTL chunk");)
			only_proof(a->png.walk = control ? first : here;)
			return a->frames > 0;
		}
	}
}

/* ---- Files for the reader of still pictures ---- */

/* The size of all data of a frame, or 0 if its end is missing. This goes on to the
 * chunk behind it. */
static size_t
data_size(Animation *a only_proof(, FrameData *part))
PROMISE(
	needs(SOURCE(a) && object(part, sizeof(*part)))
	writes(a->png.at, a->png.walk, *part)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size && returned <= a->size && APNG_WALKED(a))
	gives(STAYS_ENDED(a))
	gives(returned <= a->png.at - before(a->png.at))
	gives(!returned || (part->cut && !part->short_number && part->bytes == returned))
	gives(returned || a->png.walk.ended || part->short_number || (part->cut && !part->bytes))
	gives(!returned || before(a->png.walk.ended) || (!a->png.walk.ended && a->png.walk.frame == before(a->png.walk.frame) &&
		a->png.walk.frames == before(a->png.walk.frames)))
)
{
	size_t size = 0;
	only_proof(*part = (FrameData) { 0 };)
	for (;;)
	LOOP(
		writes(*part, size, a->png.at, a->png.walk)
		keeps(a->png.at >= entered(a->png.at) && a->png.at <= a->size && size <= a->png.at - entered(a->png.at) && APNG_WALKED(a))
		keeps(size == part->bytes && !part->cut && !part->short_number)
		keeps(!entered(a->png.walk.ended) || a->png.walk.ended)
		keeps(entered(a->png.walk.ended) || (!a->png.walk.ended && a->png.walk.frame == entered(a->png.walk.frame) &&
			a->png.walk.frames == entered(a->png.walk.frames)))
		lessens(a->size - a->png.at)
	)
	{
		const size_t at = a->png.at;
		only_proof(const ApngWalk here = a->png.walk;)
		Chunk c;
		if (!next_chunk(a, &c))
			return 0;
		only_proof(
			part->cut = APNG_CUT(c.type);
			part->short_number = APNG_SHORT(c.type, c.n);
			part->bytes += APNG_IMAGE_BYTES(c.type, c.n);
		)
		if (c.type == FCTL || c.type == IEND) {
			a->png.at = at;
			only_proof(a->png.walk = here;)
			return size;
		}
		if (c.type == FDAT) {
			if (c.n < 4)
				return 0;
			size += c.n - 4;
		} else if (c.type == IDAT)
			size += c.n;
	}
}

typedef struct {
	uint8_t *data;
	size_t length, room;
} File;

#define FILE_OF(f) (object(f, sizeof(File)) && (f)->room <= 1 << 26 && (f)->length <= (f)->room && object((f)->data, (f)->room))

#ifdef CBMC
/* One arbitrary byte, chosen once for all appends to this file. */
extern uint32_t apng_byte;
#define APNG_EARLIER(f) (apng_byte >= before((f)->length) || (f)->data[apng_byte] == before((f)->data[apng_byte]))
#define APNG_U32_BYTE(v, k) ((uint8_t) ((uint32_t) (v) >> (8 * (3u - (k)))))
#define APNG_TYPED(f, at, value) (apng_byte - (at) >= 4 || (f)->data[apng_byte] == APNG_U32_BYTE(value, apng_byte - (at)))
#define APNG_HEADER(f, at, w, h, kind) (APNG_TYPED(f, at, 0x89504e47u) && APNG_TYPED(f, (at) + 4, 0x0d0a1a0au) && \
	APNG_TYPED(f, (at) + 8, 13) && APNG_TYPED(f, (at) + 12, IHDR) && APNG_TYPED(f, (at) + 16, w) && \
	APNG_TYPED(f, (at) + 20, h) && (apng_byte - ((at) + 24) >= 5 || (f)->data[apng_byte] == (kind)[apng_byte - (at) - 24]))
/* The count here includes every data chunk, even if an append with
 * too little room did nothing. An in-range byte remembers its source. */
typedef struct {
	uint32_t count;
	uint8_t byte;
} Appended;
#define APNG_ADDED(f, part, start) ((part)->count > (f)->room - (start) || ((f)->length == (start) + (part)->count && \
	(apng_byte < (start) || apng_byte >= (f)->length || (f)->data[apng_byte] == (part)->byte)))
#endif

/* Add bytes, if there is room for them. */
static void
put(File *f, const uint8_t *from, size_t n)
PROMISE(
	needs(FILE_OF(f) && n <= 1 << 26 && object(from, n))
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
	gives(f->length == before(f->length) + (n <= f->room - before(f->length) ? n : 0))
	gives(APNG_EARLIER(f))
	gives(apng_byte < before(f->length) || apng_byte >= f->length || f->data[apng_byte] == from[apng_byte - before(f->length)])
)
{
	if (n > f->room - f->length)
		return;
	memcpy(f->data + f->length, from, n);
	f->length += n;
}

/* Begin a chunk, and end it with a place for its checksum. Our reader doesn't look at that. */
static void
begin_chunk(File *f, uint32_t type, uint32_t n)
{
	uint8_t head[8];
	put_big32(head, n);
	put_big32(head + 4, type);
	put(f, head, 8);
}

static void
end_chunk(File *f)
{
	put(f, (uint8_t[4]) { 0 }, 4);
}

/* Add the signature, and a header which ends with the given depth, type and three
 * other bytes. */
static void
put_header(File *f, int w, int h, const uint8_t kind[5])
PROMISE(
	needs(FILE_OF(f) && object(kind, 5))
	writes(f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
	gives(APNG_EARLIER(f))
	gives(before(f->length) + HEADER > f->room || (f->length == before(f->length) + HEADER &&
		APNG_HEADER(f, before(f->length), w, h, kind)))
)
{
	static const uint8_t signature[8] = { 0x89, 'P', 'N', 'G', '\r', '\n', 0x1a, '\n' };
	uint8_t sides[8];
	put(f, signature, 8);
	begin_chunk(f, IHDR, 13);
	put_big32(sides, w);
	put_big32(sides + 4, h);
	put(f, sides, 8);
	put(f, kind, 5);
	end_chunk(f);
}

/* Add the data of all chunks from one place to another. */
static void
put_data(const Animation *a, File *f, size_t at, size_t end only_proof(, Appended *part))
PROMISE(
	needs(SOURCE(a) && FILE_OF(f) && end <= a->size && object(part, sizeof(*part)))
	writes(*part, f->length, whole(f->data))
	gives(f->length >= before(f->length) && f->length <= f->room)
	gives(APNG_EARLIER(f) && part->count <= a->size && APNG_ADDED(f, part, before(f->length)))
)
{
	only_proof(
		const size_t start = f->length;
		const uint8_t saved = apng_byte < start ? f->data[apng_byte] : 0;
		*part = (Appended) { 0 };
	)
	while (at < end)
	LOOP(
		writes(at, *part, f->length, whole(f->data))
		keeps(at <= a->size && f->length >= entered(f->length) && f->length <= f->room)
		keeps(apng_byte >= start || f->data[apng_byte] == saved)
		keeps(part->count <= at && APNG_ADDED(f, part, start))
		lessens(a->size - at)
	)
	{
		const size_t size = chunk_size(a->data, a->size, at);
		if (!size)
			return;
		const uint32_t type = chunk_type(a->data + at);
		only_proof(
			const uint32_t add = APNG_IMAGE_BYTES(type, size - EMPTY_CHUNK);
			const uint32_t k = apng_byte - start - part->count;
			if (k < add)
				part->byte = a->data[APNG_ORIGIN(at, type, k)];
			part->count += add;
		)
		const size_t number = type == FDAT ? 4 : 0;
		if ((type == FDAT || type == IDAT) && size >= EMPTY_CHUNK + number)
			put(f, a->data + at + 8 + number, size - EMPTY_CHUNK - number);
		at += size;
	}
}

/* The size of a chunk that the file of a frame gets, or 0 */
static size_t
kept_size(const Animation *a, int i)
{
	return a->png.kept[i] ? chunk_size(a->data, a->size, a->png.kept[i]) : 0;
}

/* The files of the frames don't need this chunk any more. It is a part of `front`, which
 * the prover doesn't know. */
static void
leave_out(Animation *a, int i)
PROMISE(
	needs(SOURCE(a) && i >= 0 && i < KEPT)
	writes(a->png.front, bytes(a->png.kept, sizeof(a->png.kept)))
	gives(a->png.front <= before(a->png.front))
)
{
	const size_t size = kept_size(a, i);
	if (size <= a->png.front) {
		a->png.front -= size;
		a->png.kept[i] = 0;
	}
}

/* Make the file of a frame, with the data in the chunks from `at` to the next one. It has
 * parts of the whole file, so it isn't much larger. */
static uint8_t *
still_file(const Animation *a, size_t at, Rect r, size_t size, size_t *length)
PROMISE(
	needs(SOURCE(a) && a->size >= HEADER && size <= a->size - a->png.front && object(length, sizeof(*length)))
	writes(*length, heap)
	gives(returned == NULL || (object(returned, *length) && *length <= a->size + EMPTY_FILE))
	gives(heap_peak(a->size + EMPTY_FILE))
)
{
	File f = { .room = EMPTY_FILE + a->png.front + size };
	if (!(f.data = malloc(planned(f.room, PLAN_STILL_FILE(a->size)))))
		return NULL;
	put_header(&f, r.w, r.h, a->data + 24);
	only_proof(size_t kept = 0;)
	for (int i = 0; i < KEPT; i++)
	LOOP(
		writes(i, kept, f.length, whole(f.data))
		keeps(i >= 0 && i <= KEPT && f.length <= f.room)
		keeps(kept <= (size_t) i * MOST_FILE && (kept > a->png.front || f.length == HEADER + kept))
		keeps(f.length >= HEADER && APNG_HEADER(&f, 0, r.w, r.h, a->data + 24))
		lessens(KEPT - i)
	)
	{
		const size_t n = kept_size(a, i);
		only_proof(kept += n;)
		if (n)
			put(&f, a->data + a->png.kept[i], n);
	}
	begin_chunk(&f, IDAT, size);
	only_proof(Appended part;)
	put_data(a, &f, at, a->png.at only_proof(, &part));
	end_chunk(&f);
	begin_chunk(&f, IEND, 0);
	end_chunk(&f);
	*length = f.length;
	only_proof(
		const size_t data = HEADER + kept, payload = data + 8, last = data + EMPTY_CHUNK + size;
		const int fit = kept <= a->png.front && part.count == size;
		__CPROVER_assert(!fit || (*length == EMPTY_FILE + kept + size && APNG_HEADER(&f, 0, r.w, r.h, a->data + 24)),
			"the stand-alone header describes this frame and this color type");
		__CPROVER_assert(!fit || (APNG_TYPED(&f, data, size) && APNG_TYPED(&f, data + 4, IDAT) &&
			APNG_TYPED(&f, last, 0) && APNG_TYPED(&f, last + 4, IEND)), "one complete IDAT and the IEND bracket this stream");
		__CPROVER_assert(!fit || apng_byte - payload >= size || f.data[apng_byte] == part.byte,
			"the compressed byte remains in IDAT after IEND is written");
	)
	return f.data;
}

/* Read the profile once for all frames. Even when it cannot stay in the
 * result, it can tell us to leave the gamma out of each frame. */
static int
read_profile(Animation *a)
PROMISE(
	needs(SOURCE(a) && a->size >= HEADER && a->profile.bytes == NULL && a->profile.size == 0)
	writes(a->profile, a->png.front, bytes(a->png.kept, sizeof(a->png.kept)), heap)
	gives(PROFILE(a->profile) && a->png.front <= before(a->png.front))
)
{
	const size_t size = kept_size(a, 0);
	if (!size)
		return 0;
	Image still = { 0 };
	int gamma = kept_size(a, 1) != 0;
	const int status = png_read_profile(&still, a->data[25], a->data + a->png.kept[0] + 8, size - EMPTY_CHUNK, &gamma);
	a->profile = still.profile;
	leave_out(a, 0);
	if (!gamma)
		leave_out(a, 1);
	return status;
}

/* Is there a frame which goes away again, so that what was below it comes back? */
/* Proof: separate; z3 */
static int
has_temporary_frame(const Animation *a only_proof(, int *temporary))
PROMISE(
	needs(SOURCE(a) && object(temporary, sizeof(*temporary)))
	writes(*temporary)
	gives(returned == *temporary && (returned == 0 || returned == 1))
)
{
	size_t at = 8, size;
	only_proof(size_t cursor = 8; *temporary = 0;)
	while ((size = chunk_size(a->data, a->size, at)))
	LOOP(
		writes(at, size, cursor, *temporary)
		keeps(at == cursor && cursor <= a->size && !*temporary)
		lessens(a->size - at)
	)
	{
		only_proof(
			const uint32_t length = APNG_FOUR(a->data, cursor);
			__CPROVER_assert(a->size - cursor >= 12 && length <= a->size - cursor - 12 && size == length + 12,
				"the backup search examines a complete chunk");
			*temporary = APNG_BACKUP(APNG_FOUR(a->data, cursor + 4), length, length == 26 ? a->data[cursor + 32] : 0);
			cursor += 12 + length;
		)
		if (chunk_type(a->data + at) == FCTL && size == EMPTY_CHUNK + 26 && a->data[at + 8 + 24] == PREVIOUS)
			return 1;
		only_proof(__CPROVER_assert(!*temporary, "a control asking for restoration stops the search");)
		at += size;
	}
	only_proof(__CPROVER_assert(a->size - cursor < 12 || APNG_FOUR(a->data, cursor) > a->size - cursor - 12,
		"there is no complete chunk left to check for restoration");)
	return 0;
}

int
apng_open(Animation *a, const uint8_t *data, size_t size, int rgba)
{
	*a = (Animation) { .data = data, .size = size, .is_png = 1, .rgba = rgba };
	uint32_t w, h;
	if (size < 8 || size > MOST_FILE || !read_start(a, &w, &h))
		return 422;
	if (w > 8192 || h > 8192 || !acceptable(w, h, MOST_RARE_PIXELS))
		return 413;
	a->w = w;
	a->h = h;
	only_proof(__CPROVER_assert((uint32_t) a->w == w && (uint32_t) a->h == h, "the canvas has the right size");)
	const int orientation = png_orientation(data, size), status = read_profile(a);
	a->orientation = orientation ? orientation : 1;
	if (status)
		return status;
	/* These get their memory before the blocks of a single frame, which are all free again
	 * at its end. So those always find the same place. */
	const uint32_t pixels = product(h, w);
	only_proof(int temporary;)
	if (has_temporary_frame(a only_proof(, &temporary)) && !(a->below = malloc(planned(4 * pixels, PLAN_PIXELS(h, w)))))
		return 413;
	only_proof(__CPROVER_assert((a->below != NULL) == temporary, "reserve the rectangle when the search asks for it");)
	/* Others read a few pixels behind the last one. */
	a->canvas = calloc(planned_each(pixels + 4, 4, PLAN_GIF_CANVAS(pixels)));
	return a->canvas ? 0 : 413;
}

/* ---- The canvas ---- */

#ifdef CBMC
/* A point of the frame has two addresses. The saved rectangle has no
 * space between its rows. On the canvas the rows are a->w pixels apart. */
extern uint32_t apng_u, apng_v;
#define APNG_POINT(r) (apng_u < (r).w && apng_v < (r).h)
#define APNG_DENSE(r) (PRODUCT(apng_v, (r).w) + apng_u)
#define APNG_PLACE(a, r) (PRODUCT((r).y + apng_v, (a)->w) + (r).x + apng_u)
#define APNG_PAIR(a, r) (APNG_DENSE(r) < PRODUCT((r).h, (r).w) && APNG_PLACE(a, r) < PRODUCT((a)->h, (a)->w))
#define APNG_SAVED(a, r) ((a)->below[APNG_DENSE(r)] == (a)->canvas[APNG_PLACE(a, r)])
#define APNG_ROWS(a, r, rows, at) ((rows) >= 0 && (rows) <= (r).h && (at) == PRODUCT((r).y + (r).h - (rows), (a)->w) + (r).x && \
	(!(rows) || (at) <= PRODUCT((a)->h, (a)->w) - (r).w))
#define APNG_PACKED(r, rows, i) ((i) == PRODUCT((r).h - (rows), (r).w) && \
	(!(rows) || ((r).w <= PRODUCT((r).h, (r).w) && (i) <= PRODUCT((r).h, (r).w) - (r).w)))
#define APNG_BEGIN(a, r) do { \
	is_product((r).y, (a)->w, (r).y * (a)->w); \
	(void) product(0, (r).w); \
	(void) product((r).h, (r).w); \
	inside((r).y, (r).h, (a)->h, (a)->w); \
	grows((r).h, (r).w, (a)->h, (a)->w); \
	if (APNG_POINT(r)) { \
		(void) line_start(apng_v, (r).h, (r).w); \
		(void) line_start((r).y + apng_v, (a)->h, (a)->w); \
	} \
} while (0)
#define APNG_LINE(a, r, rows) do { \
	const uint32_t i_ = (r).h - (rows); \
	inside(i_, 1, (r).h, (r).w); \
	inside((r).y + i_, 1, (a)->h, (a)->w); \
	if (APNG_POINT(r)) lines_apart(apng_v, i_, (r).w); \
} while (0)
#endif

/* The rows of a rectangle in the canvas. `at` is the first pixel of each one. */
#define ROWS(a, r, at) (int at = (r).y * (a)->w + (r).x, rows = (r).h, last = pixels_of(a) - (r).w; rows > 0 && at <= last; \
	rows--, at += (a)->w)
static int
pixels_of(const Animation *a)
{
	return product(a->h, a->w);
}

#ifdef CBMC
/* Check the actual arguments passed to the compiled row operations.
 * The input can be a new frame or a saved rectangle. */
#define APNG_TARGET(dst, src) ((dst) == a->canvas + PRODUCT(r.y + painted, a->w) + r.x && \
	(src) == source + PRODUCT(painted, r.w))
#define APNG_TO_CANVAS(a, r, rows) ({ \
	APNG_LINE(a, r, rows); \
	if (APNG_POINT(r)) lines_apart((r).y + apng_v, (r).y + (r).h - (rows), (a)->w); \
})
#define draw_marked(dst, src, w_, mix_, marks_, x_) ({ \
	uint16_t *const marks_at_ = (marks_); \
	__CPROVER_assert(!erase && APNG_TARGET(dst, src) && (w_) == r.w && (mix_) == mix && (x_) == r.x && \
		marks_at_ == a->marks + PRODUCT(r.y + painted, MARK_WORDS(a->w)), "this marked row addresses the whole strip"); \
	painted++; \
	draw_marked(dst, src, w_, mix_, marks_at_, x_); \
})
#define clear_pixels(a_, y_, x_, w_) ({ \
	__CPROVER_assert(erase && (a_) == a && (y_) == r.y + painted && (x_) == r.x && (w_) == r.w, \
		"clear the next row of the previous rectangle"); \
	painted++; \
	clear_pixels(a_, y_, x_, w_); \
})
#define memcpy(dst, src, n_) ({ \
	__CPROVER_assert(!erase && !mix && !swap && !a->marks && APNG_TARGET(dst, src) && (n_) == 4 * r.w, "copy one full row of the rectangle"); \
	painted++; \
	memcpy(dst, src, n_); \
})
#define APNG_RED_BLUE(p) (((p) & 0xff00ff00) + 65536 * ((p) % 256) + (p) / 65536 % 256)
#define over(top_, bottom_) (__CPROVER_assert((top_) == p && (bottom_) == earlier, \
	"mix the new sample over the old one"), ++mixed, result = over(top_, bottom_))
#endif

/* Proof: separate; parts 2 */
static void
draw_frame(Animation *a, const uint32_t *in, Rect r, int blend)
PROMISE(
	needs(CANVAS(a) && ANIMATION_MARKS(a) && FITS(a, r) && PRODUCT(r.h, r.w) <= 1 << 26 && object(in, 4 * PRODUCT(r.h, r.w)))
	writes(ANIMATION_DRAWN(a))
)
{
	int from = 0;
	const int count = product(r.h, r.w);
	only_proof(
		APNG_BEGIN(a, r);
		const int erase = 0, mix = blend, swap = a->rgba;
		const uint32_t *const source = in;
		int painted = 0;
	)
	for ROWS(a, r, at)
	LOOP(
		writes(rows, at, from, painted, ANIMATION_DRAWN(a))
		keeps(rows <= r.h && at >= 0 && at <= last + a->w && from >= 0 && from <= count)
		keeps(APNG_ROWS(a, r, rows, at) && painted == r.h - rows && APNG_PACKED(r, rows, from))
		lessens(rows)
	)
	{
		only_proof(APNG_TO_CANVAS(a, r, rows);)
		if (from > count - r.w)
			break;
		if (a->marks) {
			a->faint |= draw_marked(a->canvas + at, in + from, r.w, blend, marks_of(a, r.y + r.h - rows), r.x);
			from += r.w;
			continue;
		}
		if (!blend && !a->rgba) {
			memcpy(a->canvas + at, in + from, 4 * r.w);
			from += r.w;
			continue;
		}
		only_proof(int written = 0;)
		for (int x = 0; x < r.w; x++)
		LOOP(writes(x, written, whole(a->canvas)) keeps(x >= 0 && x <= r.w && written == x) lessens(r.w - x))
		{
			uint32_t p = in[from + x], *const out = a->canvas + at + x;
			if (a->rgba)
				p = (p & 0xff00ff00) | (p >> 16 & 255) | (p & 255) << 16;
			only_proof(
				const uint32_t original = in[PRODUCT(painted, r.w) + written];
				__CPROVER_assert(p == (a->rgba ? APNG_RED_BLUE(original) : original) &&
					out == a->canvas + PRODUCT(r.y + painted, a->w) + r.x + written,
					"each frame sample reaches its own column with the requested channel order");
				written++;
				const uint32_t earlier = *out;
				uint32_t result = 0;
				int mixed = 0;
			)
			*out = blend && p >> 24 != 255 ? over(p, *out) : p;
			only_proof(__CPROVER_assert(mixed == (blend && p < 0xff000000) && *out == (mixed ? result : p),
				"only nonopaque over samples use the result of the mixture");)
		}
		only_proof(__CPROVER_assert(written == r.w, "every sample of the row was used"); painted++;)
		from += r.w;
	}
	only_proof(__CPROVER_assert(painted == r.h, "the whole frame is drawn");)
}

/* Take the last frame away, if it doesn't stay. Proof: separate; parts 2 */
static void
remove_last(Animation *a)
PROMISE(
	needs(CANVAS(a) && ANIMATION_BELOW(a) && ANIMATION_MARKS(a))
	writes(a->gone, ANIMATION_DRAWN(a))
	gives(a->gone == KEEP)
	gives(a->marks || !APNG_POINT(a->last) || (APNG_PAIR(a, a->last) &&
		(before(a->gone) != BACKGROUND || a->canvas[APNG_PLACE(a, a->last)] == 0) &&
		(before(a->gone) != PREVIOUS || !a->below || APNG_SAVED(a, a->last))))
)
{
	const Rect r = a->last;
	const int room = pixels_of(a), clear = a->gone == BACKGROUND;
	int from = 0;
	only_proof(
		APNG_BEGIN(a, r);
		const int erase = a->gone == BACKGROUND, mix = 0, swap = 0;
		const uint32_t *const source = a->below;
		int painted = 0;
	)
	if (clear || (a->gone == PREVIOUS && a->below))
		for ROWS(a, r, at)
		LOOP(
			writes(rows, at, from, painted, ANIMATION_DRAWN(a))
			keeps(rows <= r.h && at >= 0 && at <= last + a->w && from >= 0 && from <= room)
			keeps(APNG_ROWS(a, r, rows, at) && painted == r.h - rows && (clear || APNG_PACKED(r, rows, from)) && PRODUCT(r.h, r.w) <= room)
			keeps(a->marks || !APNG_POINT(r) || (APNG_PAIR(a, r) && (apng_v >= r.h - rows ||
				(clear ? a->canvas[APNG_PLACE(a, r)] == 0 : APNG_SAVED(a, r)))))
			lessens(rows)
		)
		{
			only_proof(APNG_TO_CANVAS(a, r, rows);)
			if (clear)
				clear_pixels(a, r.y + r.h - rows, r.x, r.w);
			else if (from <= room - r.w) {
				if (a->marks)
					draw_marked(a->canvas + at, a->below + from, r.w, 0, marks_of(a, r.y + r.h - rows), r.x);
				else
					memcpy(a->canvas + at, a->below + from, sizeof(uint32_t) * r.w);
				from += r.w;
			}
		}
	only_proof(__CPROVER_assert(painted == (erase || (a->gone == PREVIOUS && a->below) ? r.h : 0),
		"exactly the rows due for disposal are processed");)
	a->gone = KEEP;
}

#ifdef CBMC
#undef over
#undef draw_marked
#undef clear_pixels
#undef memcpy
#endif

/* Keep what will be below the next frame. Proof: separate; z3 */
static void
save(const Animation *a, Rect r)
PROMISE(
	needs(CANVAS(a) && a->below && ANIMATION_BELOW(a) && FITS(a, r) && r.w >= 1)
	writes(whole(a->below))
	gives(!APNG_POINT(r) || (APNG_PAIR(a, r) && APNG_SAVED(a, r)))
)
{
	const int room = pixels_of(a);
	int to = 0;
	only_proof(APNG_BEGIN(a, r);)
	for ROWS(a, r, at)
	LOOP(
		writes(rows, at, to, whole(a->below))
		keeps(rows <= r.h && at >= 0 && at <= last + a->w && to >= 0 && to <= room)
		keeps(APNG_ROWS(a, r, rows, at) && APNG_PACKED(r, rows, to) && PRODUCT(r.h, r.w) <= room)
		keeps(!APNG_POINT(r) || (APNG_PAIR(a, r) && (apng_v >= r.h - rows || APNG_SAVED(a, r))))
		lessens(rows)
	)
	{
		only_proof(APNG_LINE(a, r, rows);)
		if (to > room - r.w)
			break;
		memcpy(a->below + to, a->canvas + at, sizeof(uint32_t) * r.w);
		to += r.w;
	}
}

/* ---- Frames ---- */

typedef struct {
	Rect rect;
	int gone, blend;
	int64_t ticks;               /* the time */
	only_proof(unsigned numerator; int unit; uint32_t checked, x, y, w, h;)
} Frame;

/* The control chunk stays available until the corresponding image has
 * been drawn. The order is numerator, denominator, disposal, blend. */
#define FCTL_BYTE(a, k) ((a)->data[(a)->png.walk.frame + (k)])
#define FCTL_DELAY(a, k) (256u * FCTL_BYTE(a, k) + FCTL_BYTE(a, (k) + 1))
#define FCTL_FIELDS(a, f) ((a)->png.walk.frame <= (a)->size && (a)->size - (a)->png.walk.frame >= 34 && \
	(f)->numerator == FCTL_DELAY(a, 28) && (f)->unit == (FCTL_DELAY(a, 30) ? FCTL_DELAY(a, 30) : 100) && \
	(f)->gone == FCTL_BYTE(a, 32) && (f)->blend == FCTL_BYTE(a, 33))
/* Copy what was checked at this control, including on a refusal. */
#define FCTL_REFUSED(a, f) (!APNG_CONTROL((f)->checked) || !APNG_ROOM((a)->w, (a)->h, (f)->x, (f)->y, (f)->w, (f)->h))

/* Find the control chunk of the next frame. Proof: z3; separate */
static int
read_frame(Animation *a, Frame *f)
PROMISE(
	needs(SOURCE(a) && object(f, sizeof(Frame)) && a->w >= 1 && a->h >= 1)
	writes(a->png.at, a->png.walk, *f)
	gives(a->png.at >= before(a->png.at) && a->png.at <= a->size && APNG_WALKED(a))
	/* It is the next one of the walk. */
	gives(STAYS_ENDED(a))
	gives(!returned || before(a->png.walk.ended) || (!a->png.walk.ended && a->png.walk.frames == before(a->png.walk.frames) + 1))
	gives(returned || before(a->png.walk.ended) || (a->png.walk.ended ? a->png.walk.frames == before(a->png.walk.frames) :
		a->png.walk.frames == before(a->png.walk.frames) + 1 && FCTL_REFUSED(a, f)))
	gives(!returned || (FITS(a, f->rect) && f->rect.w >= 1 && f->rect.h >= 1 && f->ticks >= 0 && f->ticks < 1ll << 51))
	gives(!returned || a->png.walk.ended || FCTL_FIELDS(a, f))
	gives(!returned || (f->numerator <= 65535 && f->unit >= 1 && f->unit <= 65535 &&
		f->ticks == (2000LL * TICKS * f->numerator + f->unit) / (2 * f->unit)))
)
{
	Chunk c = { 0 };
	while (c.type != FCTL)
	LOOP(
		writes(c, a->png.at, a->png.walk)
		keeps(a->png.at >= entered(a->png.at) && a->png.at <= a->size && APNG_WALKED(a))
		keeps(c.type != FCTL || (c.at <= a->size && c.n <= a->size - c.at))
		keeps(c.type != FCTL || (c.at >= 8 && c.n == APNG_FOUR(a->data, c.at - 8)))
		keeps(!entered(a->png.walk.ended) || a->png.walk.ended)
		keeps(c.type != FCTL || a->png.at == c.at + c.n + 4)
		keeps(entered(a->png.walk.ended) || (!a->png.walk.ended && a->png.walk.frames == entered(a->png.walk.frames) + (c.type == FCTL ? 1u : 0u) && \
			(c.type != FCTL || (c.at >= 8 && a->png.walk.frame == c.at - 8))))
		lessens(a->size - a->png.at)
	)
		if (!next_chunk(a, &c) || c.type == IEND)
			return 0;
	only_proof(
		f->checked = c.n;
		__CPROVER_assert(a->png.walk.ended || (a->png.walk.frame == c.at - 8 &&
			f->checked == APNG_FOUR(a->data, c.at - 8)), "the length check concerns this control");
	)
	if (c.n != 26)
		return 0;
	const uint8_t *const p = a->data + c.at;
	const uint32_t w = big32(p + 4), h = big32(p + 8), x = big32(p + 12), y = big32(p + 16), across = a->w, down = a->h;
	const unsigned time = big16(p + 20), unit = big16(p + 22);
	only_proof(
		f->x = x;
		f->y = y;
		f->w = w;
		f->h = h;
		__CPROVER_assert(a->png.walk.ended || (a->png.walk.frame == c.at - 8 &&
			apng_says_counts(p - 8, f->x, f->y, f->w, f->h, p[24])), "this is what the file says about the frame");
	)
	if (!w || w > across || x > across - w || !h || h > down || y > down - h)
		return 0;
	f->rect = (Rect) { x, y, w, h };
	f->gone = p[24];
	f->blend = p[25];
	/* The unit is a part of a second. */
	const int parts = unit ? unit : 100;
	f->ticks = (2000LL * TICKS * time + parts) / (2 * parts);
	only_proof(
		f->numerator = time;
		f->unit = parts;
		__CPROVER_assert(a->png.walk.ended || apng_says_display(p - 8, time, parts, f->blend, f->gone),
			"the fcTL delay, blend and disposal reach the frame");
	)
	only_proof(__CPROVER_assert(SAME_PLACE(f->rect, ((Rect) { x, y, w, h })) && f->gone == p[24], "the frame has the right place and the right end");)
	return 1;
}

/* Proof: separate */
int
apng_next(Animation *a, int *duration)
{
	Frame f;
	only_proof(const int64_t earlier = a->png.late;)
	if (a->index >= a->frames || !read_frame(a, &f))
		return 422;
	only_proof(FrameData part;)
	const size_t at = a->png.at, size = data_size(a only_proof(, &part));
	only_proof(__CPROVER_assert(!size || (part.cut && !part.short_number && part.bytes == size && size <= a->png.at - at),
		"the bytes of just this frame reach the still reader");)
	/* The data and the chunks for all frames are different parts of the file. */
	if (!size || size > a->size - a->png.front)
		return 422;
	Image still = { .frames = 1 };
	still.src = still_file(a, at, f.rect, size, &still.len);
	int status = still.src ? read_png(&still) : 413;
	free_source(&still);
	profile_free(&still.profile);
	if (!status && (still.width != f.rect.w || still.height != f.rect.h))
		status = 422;
	if (a->marks)
		clear_marks(a, a->gone ? rect_join(a->last, f.rect) : f.rect);
	remove_last(a);
	(void) picture_size(f.rect.w, f.rect.h);
	exchanged(f.rect.w, f.rect.h);
	if (!status && f.gone == PREVIOUS && a->below)
		save(a, f.rect);
	if (!status)
		draw_frame(a, (const uint32_t *) still.frame, f.rect, f.blend);
	free_frame(&still);
	a->last = f.rect;
	a->gone = status ? KEEP : f.gone;
	a->index++;
	/* Don't add up what is lost by rounding. */
	a->png.late += f.ticks;
	const int64_t ms = (a->png.late + TICKS / 2) >> 24;
	*duration = ms < 0xffffff ? ms : 0xffffff;
	a->png.late -= ms * TICKS;
	only_proof(
		__CPROVER_assert(a->png.walk.ended || FCTL_FIELDS(a, &f), "the delay and display flags still belong to this frame");
		__CPROVER_assert(ms >= 0 && *duration == (ms > 0xffffff ? 0xffffff : ms) &&
			a->png.late == earlier + f.ticks - ms * TICKS && a->png.late >= -TICKS / 2 && a->png.late < TICKS / 2,
			"round elapsed ticks and keep the remainder before limiting this frame");
	)
	return status;
}

#ifdef CBMC
/* count_frame() for the frame that comes next in this file */
static void
count_apng(FrameSum *s, Rect r, int gone, const FrameSum *counted, int images, const Animation *a, const Frame *f)
{
	__CPROVER_assert(a->png.walk.ended || a->png.walk.frames == (uint32_t) images + 1, "each frame counts once");
	__CPROVER_assert(SAME_SUM(*s, *counted), "nobody else has changed the sum");
	__CPROVER_assert(SAME_PLACE(r, f->rect) && gone == f->gone, "it counts with its own place and end");
	count_frame(s, r, gone);
}
#define count_frame(s, r, gone) (count_apng(s, r, gone, &counted, images, &file, &f), counted = *(s), images++)
#endif

void
apng_count(const Animation *a, FrameSum *sum)
{
	Animation file = *a;
	Frame f;
	/* The sum after the frames so far, and how many they are */
	only_proof(FrameSum counted = *sum;)
	only_proof(int images = 0;)
	for (int i = 0; i < a->frames && i < MOST_FRAMES; i++)
	LOOP(
		writes(i, f, file.png.at, file.png.walk, sum->pixels, sum->results, sum->gone, sum->last, counted, images)
		keeps(i >= 0 && i <= MOST_FRAMES && i <= a->frames && SUM_RIGHT(sum) && file.png.at <= file.size && APNG_WALKED(&file))
		keeps((file.png.walk.ended ? a->png.walk.ended : file.png.walk.frames == (uint32_t) i) && images == i && SAME_SUM(*sum, counted))
		lessens(MOST_FRAMES - i)
	)
	{
		if (!read_frame(&file, &f))
			return;
		count_frame(sum, f.rect, f.gone);
	}
	only_proof(__CPROVER_assert(images == a->frames || images == MOST_FRAMES, "all frames count");)
}
