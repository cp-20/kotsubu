/* The container of AVIF files, https://aomediacodec.github.io/av1-avif/. Its boxes
 * are from ISO/IEC 14496-12 and 23008-12. */
#include "avif-writer.h"
#include "longer.h"
#include "simd.h"
#include <stdlib.h>
#include <string.h>
#include "av1/encoder.h"

enum { COLORS, ALPHA, TRACKS };

struct AvifWriter {
	AvifSettings settings;
	Av1 *av1[TRACKS];            /* that of the alpha channel is there if it is needed */
	Output data[TRACKS];
	uint32_t *sizes[TRACKS];     /* of each frame */
	uint32_t *durations;
	int frames;
};

/* The start of a file. Without enough room, this only counts bytes, so the same
 * steps first find out how many there are, and then write them. */
typedef struct {
	uint8_t *bytes;
	size_t size, room;
} Boxes;

/* n bytes of a number, the highest one first */
static void
put(Boxes *b, uint64_t value, int n)
{
	if (b->size + n <= b->room) {
		for (int i = 0; i < n; i++)
			b->bytes[b->size + i] = value >> 8 * (n - 1 - i);
	}
	b->size += n;
}

static void
put_text(Boxes *b, const char *text, size_t n)
{
	if (b->size + n <= b->room)
		memcpy(b->bytes + b->size, text, n);
	b->size += n;
}

/* Start a box, and return where it is. */
static size_t
box(Boxes *b, const char *type)
{
	const size_t at = b->size;
	put(b, 0, 4);
	put_text(b, type, 4);
	return at;
}

/* One with a version and flags */
static size_t
full_box(Boxes *b, const char *type, int version, unsigned flags)
{
	const size_t at = box(b, type);
	put(b, (unsigned) version << 24 | flags, 4);
	return at;
}

/* Write the size of a box when it is complete. */
static void
end(Boxes *b, size_t at)
{
	Boxes start = { b->bytes, at, b->room };
	put(&start, b->size - at, 4);
}

static void
put_brands(Boxes *b, int animated)
{
	static const char all[] = "avif" "avis" "msf1" "iso8" "mif1" "miaf" "MA1A";
	const size_t at = box(b, "ftyp");
	put_text(b, animated ? "avis" : "avif", 4);
	put(b, 0, 4);
	put_text(b, all, 4);
	if (animated)
		put_text(b, all + 4, 12);
	put_text(b, all + 16, 12);
	end(b, at);
}

static void
put_handler(Boxes *b, const char *type)
{
	const size_t at = full_box(b, "hdlr", 0, 0);
	put(b, 0, 4);
	put_text(b, type, 4);
	put(b, 0, 8);
	put(b, 0, 5);                /* and an empty name */
	end(b, at);
}

/* How a picture is coded */
static void
put_configuration(Boxes *b, const Av1Settings *s)
{
	const Av1Format format = av1_format(s);
	const size_t at = box(b, "av1C");
	put_text(b, (const char *) format.configuration, sizeof(format.configuration));
	end(b, at);
}

static int
has_profile(const AvifSettings *s)
{
	return s->colors_size > 2;
}

/* What the colors mean, with all values from 0 to 255 */
static void
put_colors(Boxes *b, const Av1Settings *s)
{
	const Av1Format format = av1_format(s);
	const size_t at = box(b, "colr");
	put_text(b, "nclx", 4);
	put(b, format.primaries, 2);
	put(b, format.transfer, 2);
	put(b, format.matrix, 2);
	put(b, 0x80, 1);
	end(b, at);
}

static void
put_profile(Boxes *b, const AvifSettings *s)
{
	const size_t at = box(b, "colr");
	put_text(b, "prof", 4);
	put_text(b, (const char *) s->colors, s->colors_size);
	end(b, at);
}

static const char alpha_name[] = "urn:mpeg:mpegB:cicp:systems:auxiliary:alpha";

static Av1Settings
settings_for(const AvifSettings *s, int track)
{
	const int animated = s->frames > 1, alpha = track == ALPHA;
	/* 2 is for colors about which the numbers say nothing. */
	const uint8_t *const numbers = !s->colors_size || (has_profile(s) && s->quality == 100) ? NULL : has_profile(s) ? (const uint8_t[]) { 2, 2 } : s->colors;
	/* Transparency nearly always is all or nothing in animations, and without a loss that takes few bytes. */
	return (Av1Settings) { .width = s->width, .height = s->height, .quality = animated && alpha ? 100 : s->quality, .halved = s->halved, .alpha = alpha,
		.animated = animated, .effort = s->effort, .searched = s->searched, .primaries = numbers ? numbers[0] : 0, .transfer = numbers ? numbers[1] : 0 };
}

/* The still picture, or the first one of an animation. `offsets` say where the
 * data of both tracks is in the file. */
static void
put_items(Boxes *b, const AvifWriter *w, const size_t offsets[TRACKS])
{
	const AvifSettings *const s = &w->settings;
	const int items = w->av1[ALPHA] ? 2 : 1;
	const size_t meta = full_box(b, "meta", 0, 0);
	put_handler(b, "pict");
	size_t at = full_box(b, "pitm", 0, 0);
	put(b, 1, 2);
	end(b, at);

	at = full_box(b, "iloc", 0, 0);
	put(b, 0x4400, 2);           /* offsets and sizes with 4 bytes */
	put(b, items, 2);
	for (int i = 0; i < items; i++) {
		put(b, i + 1, 2);
		put(b, 0, 2);
		put(b, 1, 2);        /* in one piece */
		put(b, offsets[i], 4);
		put(b, w->sizes[i][0], 4);
	}
	end(b, at);

	at = full_box(b, "iinf", 0, 0);
	put(b, items, 2);
	for (int i = 0; i < items; i++) {
		const size_t entry = full_box(b, "infe", 2, 0);
		put(b, i + 1, 2);
		put(b, 0, 2);
		put_text(b, "av01", 4);
		put(b, 0, 1);
		end(b, entry);
	}
	end(b, at);

	if (items > 1) {
		at = full_box(b, "iref", 0, 0);
		const size_t reference = box(b, "auxl");
		put(b, 2, 2);        /* the second one */
		put(b, 1, 2);
		put(b, 1, 2);        /* belongs to the first one. */
		end(b, reference);
		end(b, at);
	}

	/* Properties by their numbers: 1 size, 2 depth, 3 configuration, 4 colors, and
	 * for the alpha channel 5 depth, 6 configuration, 7 type */
	const size_t properties = box(b, "iprp"), all = box(b, "ipco");
	at = full_box(b, "ispe", 0, 0);
	put(b, s->width, 4);
	put(b, s->height, 4);
	end(b, at);
	for (int i = 0; i < items; i++) {
		const Av1Settings settings = settings_for(s, i);
		const int planes = i == ALPHA ? 1 : 3;
		at = full_box(b, "pixi", 0, 0);
		put(b, planes, 1);
		put(b, 0x080808, planes);
		end(b, at);
		put_configuration(b, &settings);
		if (i == ALPHA) {
			at = full_box(b, "auxC", 0, 0);
			put_text(b, alpha_name, sizeof(alpha_name));
			end(b, at);
		}
		else
			put_colors(b, &settings);
	}
	if (has_profile(s))
		put_profile(b, s);
	end(b, all);
	at = full_box(b, "ipma", 0, 0);
	put(b, items, 4);
	/* Readers have to know the properties with 0x80. */
	put(b, 1, 2);
	put(b, 4 + has_profile(s), 1);
	put(b, 0x01028304, 4);
	/* The last one */
	if (has_profile(s))
		put(b, 2 + 3 * items, 1);
	if (items > 1) {
		put(b, 2, 2);
		put(b, 4, 1);
		put(b, 0x01058607, 4);
	}
	end(b, at);
	end(b, properties);
	end(b, meta);
}

/* No rotation */
static void
put_matrix(Boxes *b)
{
	static const uint32_t matrix[9] = { 1 << 16, 0, 0, 0, 1 << 16, 0, 0, 0, 1 << 30 };
	for (int i = 0; i < 9; i++)
		put(b, matrix[i], 4);
}

/* Entries for frames with the same duration in a row */
static void
put_times(Boxes *b, const AvifWriter *w)
{
	uint32_t entries = 1;
	for (int i = 1; i < w->frames; i++)
		entries += w->durations[i] != w->durations[i - 1];
	const size_t at = full_box(b, "stts", 0, 0);
	put(b, entries, 4);
	for (int i = 0; i < w->frames;) {
		const int first = i;
		while (++i < w->frames && w->durations[i] == w->durations[first])
			;
		put(b, i - first, 4);
		put(b, w->durations[first], 4);
	}
	end(b, at);
}

/* The samples of a track, which are next to each other in the file */
static void
put_samples(Boxes *b, const AvifWriter *w, int track, size_t offset)
{
	const AvifSettings *const s = &w->settings;
	const Av1Settings settings = settings_for(s, track);
	const size_t all = box(b, "stbl");
	size_t at = full_box(b, "stsd", 0, 0);
	put(b, 1, 4);
	const size_t entry = box(b, "av01");
	put(b, 0, 6);
	put(b, 1, 2);
	put(b, 0, 8);
	put(b, 0, 8);
	put(b, s->width, 2);
	put(b, s->height, 2);
	put(b, 72 << 16, 4);         /* pixels per inch */
	put(b, 72 << 16, 4);
	put(b, 0, 4);
	put(b, 1, 2);
	for (int i = 0; i < 4; i++)
		put(b, 0, 8);        /* the name of the encoder */
	put(b, 24, 2);
	put(b, 0xffff, 2);
	put_configuration(b, &settings);
	if (track == COLORS) {
		put_colors(b, &settings);
		if (has_profile(s))
			put_profile(b, s);
	}
	/* Pixels can come from other frames, and from their own one. */
	const size_t constraints = full_box(b, "ccst", 0, 0);
	put(b, 0x7c000000, 4);
	end(b, constraints);
	if (track == ALPHA) {
		const size_t type = full_box(b, "auxi", 0, 0);
		put_text(b, alpha_name, sizeof(alpha_name));
		end(b, type);
	}
	end(b, entry);
	end(b, at);

	put_times(b, w);
	at = full_box(b, "stsc", 0, 0);
	put(b, 1, 4);
	put(b, 1, 4);
	put(b, w->frames, 4);
	put(b, 1, 4);
	end(b, at);
	at = full_box(b, "stsz", 0, 0);
	put(b, 0, 4);
	put(b, w->frames, 4);
	for (int i = 0; i < w->frames; i++)
		put(b, w->sizes[track][i], 4);
	end(b, at);
	at = full_box(b, "stco", 0, 0);
	put(b, 1, 4);
	put(b, offset, 4);
	end(b, at);
	/* Only the first frame can be shown without another one. */
	at = full_box(b, "stss", 0, 0);
	put(b, 1, 4);
	put(b, 1, 4);
	end(b, at);
	end(b, all);
}

/* `once` is the time for playing it once, `all` for all plays or -1. */
static void
put_track(Boxes *b, const AvifWriter *w, int track, size_t offset, uint64_t once, uint64_t all)
{
	const AvifSettings *const s = &w->settings;
	const size_t whole = box(b, "trak");
	size_t at = full_box(b, "tkhd", 1, 1);
	put(b, 0, 8);                /* The writer doesn't tell the time. */
	put(b, 0, 8);
	put(b, track + 1, 4);
	put(b, 0, 4);
	put(b, all, 8);
	put(b, 0, 8);
	put(b, 0, 8);
	put_matrix(b);
	put(b, (unsigned) s->width << 16, 4);
	put(b, (unsigned) s->height << 16, 4);
	end(b, at);
	if (track == ALPHA) {
		at = box(b, "tref");
		const size_t reference = box(b, "auxl");
		put(b, 1, 4);
		end(b, reference);
		end(b, at);
	}
	at = box(b, "edts");
	const size_t list = full_box(b, "elst", 1, all != once);
	put(b, 1, 4);
	put(b, once, 8);
	put(b, 0, 8);
	put(b, 1 << 16, 4);
	end(b, list);
	end(b, at);

	const size_t media = box(b, "mdia");
	at = full_box(b, "mdhd", 1, 0);
	put(b, 0, 8);
	put(b, 0, 8);
	put(b, 1000, 4);
	put(b, once, 8);
	put(b, 0x55c40000, 4);       /* without a language */
	end(b, at);
	put_handler(b, track == ALPHA ? "auxv" : "pict");
	const size_t information = box(b, "minf");
	at = full_box(b, "vmhd", 0, 1);
	put(b, 0, 8);
	end(b, at);
	at = box(b, "dinf");
	const size_t references = full_box(b, "dref", 0, 0);
	put(b, 1, 4);
	end(b, full_box(b, "url ", 0, 1)); /* this file */
	end(b, references);
	end(b, at);
	put_samples(b, w, track, offset);
	end(b, information);
	end(b, media);
	end(b, whole);
}

static void
put_movie(Boxes *b, const AvifWriter *w, const size_t offsets[TRACKS])
{
	const int tracks = w->av1[ALPHA] ? 2 : 1;
	uint64_t once = 0;
	for (int i = 0; i < w->frames; i++)
		once += w->durations[i];
	/* The highest number means that it never ends. */
	uint64_t plays = w->settings.plays;
	if (plays > INT32_MAX)
		plays = INT32_MAX;
	if (plays > (UINT64_MAX - 1) / once)
		plays = (UINT64_MAX - 1) / once;
	const uint64_t all = plays ? plays * once : UINT64_MAX;

	const size_t whole = box(b, "moov"), at = full_box(b, "mvhd", 1, 0);
	put(b, 0, 8);
	put(b, 0, 8);
	put(b, 1000, 4);
	put(b, all, 8);
	put(b, 1 << 16, 4);
	put(b, 1 << 8, 2);
	put(b, 0, 8);
	put(b, 0, 2);
	put_matrix(b);
	for (int i = 0; i < 3; i++)
		put(b, 0, 8);
	put(b, tracks + 1, 4);
	end(b, at);
	for (int i = 0; i < tracks; i++)
		put_track(b, w, i, offsets[i], once, all);
	end(b, whole);
}

static void
put_start(Boxes *b, const AvifWriter *w, size_t start)
{
	const size_t offsets[TRACKS] = { start, start + w->data[COLORS].size };
	const int animated = w->settings.frames > 1;
	put_brands(b, animated);
	put_items(b, w, offsets);
	if (animated)
		put_movie(b, w, offsets);
	put(b, 8 + w->data[COLORS].size + w->data[ALPHA].size, 4);
	put_text(b, "mdat", 4);
}

AvifWriter *
avif_new(const AvifSettings *settings)
{
	AvifWriter *const w = calloc(1, sizeof(*w));
	if (!w)
		return NULL;
	w->settings = *settings;
	const Av1Settings colors = settings_for(settings, COLORS);
	uint32_t *const numbers = malloc((TRACKS + 1) * sizeof(uint32_t) * settings->frames);
	w->durations = numbers;
	if (!numbers || !(w->av1[COLORS] = av1_new(&colors))) {
		avif_free(w);
		return NULL;
	}
	for (int i = 0; i < TRACKS; i++)
		w->sizes[i] = numbers + (i + 1) * settings->frames;
	return w;
}

void
avif_free(AvifWriter *w)
{
	if (!w)
		return;
	for (int i = 0; i < TRACKS; i++) {
		av1_free(w->av1[i]);
		output_clear(&w->data[i]);
	}
	free(w->durations);
	free(w);
}

static __attribute__((noinline)) int
is_opaque(const uint8_t *rgba, size_t pixels)
{
	vec all = wasm_i8x16_const_splat(-1);
	uint8_t rest = 255;
	size_t i = 0;
	for (; i + 4 <= pixels; i += 4)
		all = wasm_v128_and(all, wasm_v128_load(rgba + 4 * i));
	for (; i < pixels; i++)
		rest &= rgba[4 * i + 3];
	return rest == 255 && !wasm_v128_any_true(wasm_u32x4_shr(wasm_v128_not(all), 24));
}

/* Code a picture for the frame with a number. */
static int
add_track(AvifWriter *w, int track, int frame, const uint8_t *data, const uint8_t *before, int top, int bottom)
{
	Output *const out = &w->data[track];
	const size_t start = out->size;
	const AvifSettings *const s = &w->settings;
	const int across = (s->width + 15) & ~15, down = (s->height + 15) & ~15, halved = s->input == AVIF_HALVED;
	Av1Picture p = { .rgba = data, .stride = 4 * s->width, .before = before, .top = top, .bottom = bottom };
	if (s->input != AVIF_PIXELS) {
		const size_t size = (size_t) (across >> halved) * (down >> halved);
		p = (Av1Picture) { .planes = { data, data + (size_t) across * down, data + (size_t) across * down + size }, .stride = across };
	}
	if (!av1_picture(w->av1[track], &p, out))
		return 0;
	w->sizes[track][frame] = out->size - start;
	return 1;
}

/* The alpha channel starts when a pixel is transparent. All frames before that one were opaque. */
static int
start_alpha(AvifWriter *w, const uint8_t *before)
{
	const Av1Settings alpha = settings_for(&w->settings, ALPHA);
	w->av1[ALPHA] = av1_new(&alpha);
	for (int i = 0; w->av1[ALPHA] && i < w->frames; i++) {
		if (!add_track(w, ALPHA, i, before, i ? before : NULL, 0, 0))
			return 0;
	}
	return w->av1[ALPHA] != NULL;
}

void
avif_set_quality(AvifWriter *w, int quality)
{
	w->settings.quality = quality;
	av1_set_quality(w->av1[COLORS], quality);
}

void
avif_set_plays(AvifWriter *w, unsigned plays)
{
	w->settings.plays = plays;
}

int
avif_add(AvifWriter *w, const uint8_t *data, const uint8_t *before, int top, int bottom, unsigned duration)
{
	const AvifSettings *const s = &w->settings;
	if (w->frames == s->frames)
		return 0;
	w->durations[w->frames] = duration ? duration : 1;
	/* The rows that stay were opaque in the last frame. */
	if (!before)
		top = 0, bottom = s->height;
	if (!w->av1[ALPHA] && s->input == AVIF_PIXELS && bottom > top && !is_opaque(data + (size_t) 4 * s->width * top, (size_t) s->width * (bottom - top)) && (s->opaque || !start_alpha(w, before)))
		return 0;
	if (!add_track(w, COLORS, w->frames, data, before, top, bottom) || (w->av1[ALPHA] && !add_track(w, ALPHA, w->frames, data, before, top, bottom)))
		return 0;
	w->frames++;
	return 1;
}

int
avif_longer(AvifWriter *w, unsigned duration)
{
	uint32_t *const last = w->durations + (w->frames ? w->frames - 1 : 0);
	/* The format has 32 bits, but a longer frame can't come from a file, either. */
	const uint32_t all = w->frames >= FEWEST_FRAMES ? longer_time(*last, duration, 0xffffff) : 0;
	if (all)
		*last = all;
	return all > 0;
}

size_t
avif_size(const AvifWriter *w)
{
	return w->data[COLORS].size + w->data[ALPHA].size;
}

int
avif_finish(AvifWriter *w, Output *out)
{
	Boxes b = { 0 };
	put_start(&b, w, 0);
	*out = w->data[COLORS];
	w->data[COLORS] = (Output) { .size = out->size };
	b.room = b.size;
	b.bytes = output_replace(out, 0, b.size);
	if (!b.bytes)
		return 0;
	b.size = 0;
	put_start(&b, w, b.room);
	w->data[COLORS].size = 0;
	for (const Piece *p = piece_at(w->data[ALPHA].first); p; p = piece_at(p->next)) {
		if (!output_write(out, p->data, p->size))
			return 0;
	}
	return 1;
}
