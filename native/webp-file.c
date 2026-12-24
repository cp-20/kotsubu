#include "webp-file.h"
#include <string.h>
#include "bytes.h"

/* A number of 32 bits in the order of the file */
#define NAME(a, b, c, d) ((uint32_t) (d) << 24 | (c) << 16 | (b) << 8 | (a))
enum { LOSSY = NAME('V', 'P', '8', ' '), LOSSLESS = NAME('V', 'P', '8', 'L'), ALPHA = NAME('A', 'L', 'P', 'H'),
	EXTENDED = NAME('V', 'P', '8', 'X'), ANIMATION = NAME('A', 'N', 'I', 'M'), FRAME = NAME('A', 'N', 'M', 'F'),
	PROFILE = NAME('I', 'C', 'C', 'P'), METADATA = NAME('E', 'X', 'I', 'F') };

typedef struct {
	uint32_t name;
	Span data;
} Chunk;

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
	gives(returned || (place.size >= 5 && p->w >= 1 && p->w <= 1 << 14 && p->h >= 1 && p->h <= 1 << 14))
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
	do
	LOOP(
		writes(at, c, more)
		keeps(at <= end)
		lessens(end - at)
	)
		if ((more = webp_chunk(data, &at, end, &c)) <= 0)
			return 422;
	while (!has_place(c.name));
	const int extended = c.name == EXTENDED;
	if (extended) {
		/* More fields may follow. */
		if (c.data.size < 10)
			return 422;
		const uint8_t *const d = data + c.data.at;
		animated = d[0] >> 1 & 1;
		f->w = 1 + little24(d + 4);
		f->h = 1 + little24(d + 7);
	}
	f->end = end;
	at = 12;
	for (uint32_t start = at; (more = webp_chunk(data, &at, end, &c)) > 0; start = at)
	LOOP(
		writes(at, start, c, more, controlled, *f)
		keeps(at <= end && start == at && f->end == end && f->next <= end && f->frames >= 0 && (uint32_t) f->frames <= at / 8)
		keeps(INSIDE(f->profile, end) && INSIDE(f->exif, end) && INSIDE(f->still.alpha, end))
		keeps(!f->still.data.at || PICTURE(f->still, end))
		keeps(f->w == entered(f->w) && f->h == entered(f->h))
		lessens(end - at)
	)
	{
		if (c.name == PROFILE && !f->profile.at)
			f->profile = c.data;
		else if (c.name == METADATA && !f->exif.at)
			f->exif = c.data;
		else if (animated && c.name == ANIMATION && !controlled) {
			if (c.data.size < 6)
				return 422;
			f->background = little32(data + c.data.at);
			f->plays = little16(data + c.data.at + 4);
			controlled = 1;
		}
		else if (animated && c.name == FRAME && !f->frames++)
			f->next = start;
		else if (!animated && c.name == ALPHA && !f->still.data.at)
			f->still.alpha = c.data;
		else if (!animated && (c.name == LOSSY || c.name == LOSSLESS) && !f->still.data.at &&
			webp_picture(data, c.data, c.name == LOSSLESS, &f->still))
			return 422;
	}
	if (more < 0 || (animated ? !controlled || !f->frames : !f->still.data.at))
		return 422;
	if (!extended) {
		f->w = f->still.w;
		f->h = f->still.h;
	}
	return animated || (f->still.w == f->w && f->still.h == f->h) ? 0 : 422;
}

int
webp_frame(WebpFile *f, const uint8_t *data, WebpFrame *frame)
{
	Chunk c = { 0 };
	do
	LOOP(
		writes(c, f->next)
		keeps(f->next <= f->end)
		lessens(f->end - f->next)
	)
		if (webp_chunk(data, &f->next, f->end, &c) <= 0)
			return 422;
	while (c.name != FRAME);
	if (c.data.size < 16)
		return 422;
	const uint8_t *const d = data + c.data.at;
	*frame = (WebpFrame) { .place = { .x = 2 * little24(d), .y = 2 * little24(d + 3) },
		.duration = little24(d + 12), .blend = !(d[15] & 2), .gone = d[15] & 1 };
	uint32_t at = c.data.at + 16;
	const uint32_t end = c.data.at + c.data.size;
	Rect *const r = &frame->place;
	WebpPicture *const p = &frame->picture;
	while (webp_chunk(data, &at, end, &c) > 0)
	LOOP(
		writes(at, c, p->alpha)
		keeps(at <= end && INSIDE(p->alpha, end))
		lessens(end - at)
	)
	{
		if (c.name == ALPHA && !p->alpha.at)
			p->alpha = c.data;
		if (c.name == LOSSY || c.name == LOSSLESS) {
			if (webp_picture(data, c.data, c.name == LOSSLESS, p))
				return 422;
			/* The frame repeats this size. */
			r->w = p->w;
			r->h = p->h;
			return r->w > f->w - r->x || r->h > f->h - r->y ? 422 : 0;
		}
	}
	return 422;
}
