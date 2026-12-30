#include "webp-file.h"
#include <string.h>
#include "bytes.h"

/* The proofs take the same steps from chunk to chunk, see proofs/memory/webp-walk.h. */
#ifdef CBMC
#define walk_begins(walk, start) ((void) ((walk) = (start)))
#define walk_chunk(walk, data) ((void) ((walk) = webp_says_chunk(walk, data)))
#else
#define walk_begins(walk, start) ((void) 0)
#define walk_chunk(walk, data) ((void) 0)
#endif

/* A number of 32 bits in the order of the file */
#define NAME(a, b, c, d) ((uint32_t) (d) << 24 | (c) << 16 | (b) << 8 | (a))
enum { LOSSY = NAME('V', 'P', '8', ' '), LOSSLESS = NAME('V', 'P', '8', 'L'), ALPHA = NAME('A', 'L', 'P', 'H'),
	EXTENDED = NAME('V', 'P', '8', 'X'), ANIMATION = NAME('A', 'N', 'I', 'M'), FRAME = NAME('A', 'N', 'M', 'F'),
	PROFILE = NAME('I', 'C', 'C', 'P'), METADATA = NAME('E', 'X', 'I', 'F') };

typedef struct {
	uint32_t name;
	Span data;
} Chunk;

/* In promises: the reader and the walk are at the same chunk. */
#define WALKS_AT(walk, place, last) (!(walk).ended && (walk).at == (place) && (walk).end == (last))

static uint32_t
little24(const uint8_t *p)
{
	return p[0] | p[1] << 8 | p[2] << 16;
}

/* Go on to the next chunk. Returns 0 at the end, and -1 if a part is missing. */
static int
webp_chunk(const uint8_t *data, uint32_t *at, uint32_t end, Chunk *c)
PROMISE(
	needs(end <= 1 << 28 && object(data, end) && object(at, sizeof(*at)) && *at <= end && object(c, sizeof(*c)))
	writes(*at, *c)
	gives(*at >= before(*at) && *at <= end)
	gives(returned <= 0 || (*at >= before(*at) + 8 && c->data.at == before(*at) + 8 && INSIDE(c->data, end)))
	gives(returned <= 0 || (c->name == WEBP_FOUR(data, before(*at)) && c->data.size == WEBP_FOUR(data, before(*at) + 4) && *at == WEBP_BEHIND(before(*at), c->data.size, end)))
	gives(returned > 0 || end - before(*at) < 8 || WEBP_FOUR(data, before(*at) + 4) > end - before(*at) - 8)
)
{
	if (end - *at < 8)
		return 0;
	const uint32_t start = *at + 8, size = little32(data + *at + 4), room = end - start;
	if (size > room)
		return -1;
	*c = (Chunk) { little32(data + *at), { start, size } };
	/* The next one begins at an even place. */
	*at = start + size + (size & 1 && size < room);
	return 1;
}

/* Read the size of a picture from its data. */
static int
webp_picture(const uint8_t *data, Span place, int lossless, WebpPicture *p)
PROMISE(
	needs(place.at <= 1 << 28 && place.size <= 1 << 28 && object(data, place.at + place.size) && object(p, sizeof(*p)))
	writes(p->data, p->lossless, p->w, p->h, p->translucent)
	gives(p->data.at == place.at && p->data.size == place.size)
	gives(!returned || !WEBP_PICTURE_HEADER(data + place.at, place.size, lossless))
	gives(returned || (p->lossless == lossless && (lossless || p->translucent == !!p->alpha.at)))
	gives(returned || (place.size >= 5 && p->w >= 1 && p->w <= 1 << 14 && p->h >= 1 && p->h <= 1 << 14))
	gives(returned || (lossless ? place.size >= 5 && p->w == (int) (1 + WEBP_FOUR(data, place.at + 1) % 16384) && p->h == (int) (1 + WEBP_FOUR(data, place.at + 1) / 16384 % 16384) :
		place.size >= 10 && p->w == (int) (WEBP_TWO(data, place.at + 6) % 16384) && p->h == (int) (WEBP_TWO(data, place.at + 8) % 16384)))
)
{
	const uint8_t *const d = data + place.at;
	p->data = place;
	p->lossless = lossless;
	if (lossless) {
		if (place.size < 5 || d[0] != 0x2f)
			return 422;
		const uint32_t about = little32(d + 1);
		p->w = 1 + (about & 0x3fff);
		p->h = 1 + (about >> 14 & 0x3fff);
		p->translucent = about >> 28 & 1;
		return 0;
	}
	/* A key frame has a start code here. */
	if (place.size < 10 || d[0] & 1 || d[3] != 0x9d || d[4] != 1 || d[5] != 0x2a)
		return 422;
	p->w = little16(d + 6) & 0x3fff;
	p->h = little16(d + 8) & 0x3fff;
	p->translucent = p->alpha.at > 0;
	return p->w && p->h ? 0 : 422;
}

/* Has this chunk its place in the order of RFC 9649, 2.7? Metadata and unknown ones can be anywhere, also in front of VP8X. */
static int
has_place(uint32_t name)
{
	return name == EXTENDED || name == PROFILE || name == ANIMATION || name == FRAME || name == ALPHA || name == LOSSY ||
		name == LOSSLESS;
}

int
webp_file(WebpFile *f, const uint8_t *data, size_t size)
{
	*f = (WebpFile) { 0 };
	if (size < 12 || memcmp(data, "RIFF", 4) || memcmp(data + 8, "WEBP", 4))
		return 422;
	const uint32_t length = little32(data + 4);
	/* The file may go on with something else. */
	const uint32_t end = length < size - 8 ? length + 8 : size;
	uint32_t at = 12;
	Chunk c = { 0 };
	int animated = 0, controlled = 0, more;
	if (end < at)
		return 422;
	only_proof(WebpWalk walk;)
	walk_begins(walk, webp_says_file(data, size));
	do
	LOOP(
		writes(at, c, more, walk)
		keeps(at <= end && WALKS_AT(walk, at, end) && walk.canvas == 0)
		lessens(end - at)
	)
	{
		if ((more = webp_chunk(data, &at, end, &c)) <= 0)
			return 422;
		walk_chunk(walk, data);
	} while (!has_place(c.name));
	const int extended = c.name == EXTENDED;
	/* What the proofs know about the canvas */
	only_proof(int across = 0, down = 0;)
	if (extended) {
		/* More fields may follow. */
		if (c.data.size < 10)
			return 422;
		const uint8_t *const d = data + c.data.at;
		animated = d[0] >> 1 & 1;
		f->w = 1 + little24(d + 4);
		f->h = 1 + little24(d + 7);
		only_proof(across = f->w;)
		only_proof(down = f->h;)
		only_proof(__CPROVER_assert(walk.canvas == c.data.at - 8 && webp_says_canvas(d - 8, across, down), "the first VP8X chunk has the size of the canvas");)
	}
	f->end = end;
	at = 12;
	walk_begins(walk, webp_says_file(data, size));
	/* A still picture has no frames, and nobody asks for the first one. */
	walk_begins(f->walk, ((WebpWalk) { .end = end, .ended = 1 }));
	for (uint32_t start = at; (more = webp_chunk(data, &at, end, &c)) > 0; start = at)
	LOOP(
		writes(at, start, c, more, controlled, *f, walk)
		keeps(at <= end && start == at && f->end == end && f->next <= end && f->frames >= 0 && (uint32_t) f->frames <= at / 8)
		keeps(INSIDE(f->profile, end) && INSIDE(f->exif, end) && INSIDE(f->still.alpha, end))
		keeps(!f->still.data.at || PICTURE(f->still, end))
		keeps(f->w == entered(f->w) && f->h == entered(f->h))
		keeps(animated || !f->frames)
		keeps(WALKS_AT(walk, at, end) && (!animated || walk.frames == (uint32_t) f->frames))
		keeps(CHUNKS_WALKED(f) && (f->frames ? !f->walk.ended && !f->walk.frames : f->walk.ended))
		lessens(end - at)
	)
	{
		only_proof(const WebpWalk here = walk;)
		walk_chunk(walk, data);
		if (c.name == PROFILE && !f->profile.at)
			f->profile = c.data;
		else if (c.name == METADATA && !f->exif.at)
			f->exif = c.data;
		else if (animated && c.name == ANIMATION && !controlled) {
			if (c.data.size < 6)
				return 422;
			f->plays = little16(data + c.data.at + 4);
			controlled = 1;
		}
		else if (animated && c.name == FRAME && !f->frames++) {
			f->next = start;
			walk_begins(f->walk, here);
		}
		else if (!animated && c.name == ALPHA && !f->still.data.at)
			f->still.alpha = c.data;
		else if (!animated && (c.name == LOSSY || c.name == LOSSLESS) && !f->still.data.at &&
			webp_picture(data, c.data, c.name == LOSSLESS, &f->still))
			return 422;
	}
	walk_chunk(walk, data);
	only_proof(__CPROVER_assert(walk.ended, "the walk has seen all chunks");)
	only_proof(f->all = walk.frames;)
	if (more < 0 || (animated ? !controlled || !f->frames : !f->still.data.at))
		return 422;
	if (!extended) {
		f->w = f->still.w;
		f->h = f->still.h;
	}
	only_proof(__CPROVER_assert(!animated || (f->w == across && f->h == down), "the canvas has the right size");)
	return animated || (f->still.w == f->w && f->still.h == f->h) ? 0 : 422;
}

/* Proof: separate; z3; parts 3 */
int
webp_frame(WebpFile *f, const uint8_t *data, WebpFrame *frame)
{
	Chunk c = { 0 };
	only_proof(frame->refused = 0;)
	do
	LOOP(
		writes(c, f->next, f->walk, frame->refused)
		keeps(f->next <= f->end && CHUNKS_WALKED(f) && !f->walk.ended == !entered(f->walk.ended) && f->walk.frames == entered(f->walk.frames))
		lessens(f->end - f->next)
	)
	{
		const int more = webp_chunk(data, &f->next, f->end, &c);
		walk_chunk(f->walk, data);
		only_proof(frame->refused = f->walk.ended;)
		if (more <= 0)
			return 422;
	} while (c.name != FRAME);
	only_proof(__CPROVER_assert(f->walk.ended || (f->walk.frame == c.data.at - 8 && c.data.size == WEBP_FOUR(data, f->walk.frame + 4)),
		"the frame length belongs to the next ANMF chunk");)
	only_proof(frame->refused = !WEBP_ANMF_HEADER(c.data.size);)
	if (c.data.size < 16)
		return 422;
	const uint8_t *const d = data + c.data.at;
	*frame = (WebpFrame) { .place = { .x = 2 * little24(d), .y = 2 * little24(d + 3) },
		.duration = little24(d + 12), .blend = !(d[15] & 2), .gone = d[15] & 1 };
	only_proof(const WebpFrame said = *frame;)
	only_proof(__CPROVER_assert(f->walk.ended || (f->walk.frame == c.data.at - 8 && webp_says_place(d - 8, said.place.x, said.place.y, said.gone)),
		"the frame begins at the right place");)
	only_proof(__CPROVER_assert(webp_says_display(d - 8, said.duration, said.blend, said.gone),
		"the ANMF delay and both display flags reach the frame");)
	uint32_t at = c.data.at + 16;
	const uint32_t end = c.data.at + c.data.size;
	only_proof(WebpWalk walk;)
	walk_begins(walk, webp_says_inside(data, c.data.at - 8));
	Rect *const r = &frame->place;
	WebpPicture *const p = &frame->picture;
	while (webp_chunk(data, &at, end, &c) > 0)
	LOOP(
		writes(at, c, p->alpha, walk, frame->refused)
		keeps(at <= end && INSIDE(p->alpha, end))
		keeps(WALKS_AT(walk, at, end) && walk.picture == 0)
		lessens(end - at)
	)
	{
		walk_chunk(walk, data);
		if (c.name == ALPHA && !p->alpha.at)
			p->alpha = c.data;
		if (c.name == LOSSY || c.name == LOSSLESS) {
			only_proof(__CPROVER_assert(walk.picture == c.data.at - 8 && c.data.size == WEBP_FOUR(data, walk.picture + 4) &&
				(c.name == LOSSLESS) == (WEBP_FOUR(data, walk.picture) == WEBP_NAMED_VP8L), "the first picture supplies the header");)
			only_proof(frame->refused = !WEBP_PICTURE_HEADER(data + c.data.at, c.data.size, c.name == LOSSLESS);)
			if (webp_picture(data, c.data, c.name == LOSSLESS, p))
				return 422;
			/* The frame repeats this size. */
			r->w = p->w;
			r->h = p->h;
			only_proof(__CPROVER_assert(walk.picture == c.data.at - 8 && webp_says_size(data + c.data.at - 8, r->w, r->h), "the frame has the size of its picture");)
			only_proof(__CPROVER_assert(r->x == said.place.x && r->y == said.place.y && frame->gone == said.gone, "it stays at this place");)
			only_proof(frame->refused = !WEBP_FRAME_FITS(f->w, f->h, r->x, r->y, r->w, r->h);)
			return r->w > f->w - r->x || r->h > f->h - r->y ? 422 : 0;
		}
	}
	only_proof(walk_chunk(walk, data); frame->refused = walk.ended && !walk.picture;)
	return 422;
}
