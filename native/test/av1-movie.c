/* Compares frames that refer to others with those of libaom: every plane has to be the same.
 *
 *   av1-movie [ROUNDS [SEED]]
 *   av1-movie FILE...           streams that somebody else has made, with a delimiter before each shown frame */
#include "av1-random.h"
#include "../av1/movie.h"

enum { MOST_FRAMES = 12, MOST_SIZE = 1 << 20 };

/* The units of a stream, each with one frame */
typedef struct {
	uint8_t *data;
	uint32_t starts[MOST_FRAMES + 1];
	int count;
} Units;

/* What was decoded, for the messages, and how often each tool was used */
static char what[600];

static void
describe(const Frame *f)
{
	snprintf(what, sizeof(what), "type %d, %d x %d (%d), shown %d, existing %d, primary %d, two %d, usual %d, warps %d, moves %d, filter %d, field %d, whole %d, fine %d, segments %d, "
		"edges %d %d %d %d, deltas %d %d, cdef %d, restored %d %d %d, lossless %d, copies %d, steps %d, grain %d",
		f->type, f->coded_w, f->h, f->w, f->shown, f->existing, f->primary, f->choose_references, f->skip_modes, f->warps, f->switchable_motion, f->filter,
		f->motion_field, f->whole_vectors, f->fine_vectors, f->segments, f->levels[0], f->levels[1], f->levels[2], f->levels[3],
		f->level_deltas, f->delta_level, f->cdef, f->restoration[0], f->restoration[1], f->restoration[2], f->all_lossless, f->copies, f->delta_step, f->grain.on);
}

/* After many rounds, the free memory of the sanitizers is in pieces that are too small. Nothing can be compared then. */
static _Noreturn void
stop(void)
{
	puts("av1-movie: no memory is left for more rounds");
	exit(2);
}

static aom_codec_ctx_t
new_other(void)
{
	aom_codec_ctx_t aom;
	const aom_codec_dec_cfg_t config = { 1, 0, 0, 1 };
	if (aom_codec_dec_init(&aom, aom_codec_av1_dx(), &config, 0))
		stop();
	return aom;
}

static Movie *
new_movie(void)
{
	Movie *m;
	if (movie_open(&m))
		stop();
	return m;
}

/* Is the frame that is shown the other picture? */
static int
same_frame(Movie *m, const aom_image_t *other, const char *name)
{
	const Shown *shown = movie_shown(m);
	if (!m->shown || !other) {
		if (!m->shown != !other)
			fail("%s: %s frame (%s)", name, other ? "there is another" : "no other", what);
		return !m->shown == !other;
	}
	if (other->d_w != (unsigned) m->shown->w || other->d_h != (unsigned) m->shown->h) {
		fail("%s: %d x %d instead of %d x %d", name, m->shown->w, m->shown->h, other->d_w, other->d_h);
		return 0;
	}
	while (shown->end < shown->h && !movie_rows(m))
		for (int plane = 0; plane < shown->planes; plane++) {
			const int half_w = plane ? shown->half_w : 0, half_h = plane ? shown->half_h : 0, w = (shown->w + half_w) >> half_w;
			for (int y = shown->first >> half_h; y < (shown->end + half_h) >> half_h; y++) {
				const uint8_t *const p = shown->rows[plane] + (y - (shown->first >> half_h)) * shown->stride[plane];
				const uint8_t *const q = other->planes[plane] + y * other->stride[plane];
				for (int x = 0; x < w; x++) {
					const int is = sample(p, x, shown->bits > 8), should = sample(q, x, other->fmt & AOM_IMG_FMT_HIGHBITDEPTH);
					if (is != should && is_wild(&m->now)) {
						wild_differences++;
						return 0;
					}
					if (is != should) {
						fail("%s: plane %d at %d, %d: %d instead of %d (%s)", name, plane, x, y, is, should, what);
						return 0;
					}
				}
			}
		}
	return 1;
}

/* A header for another frame that is possible after those before it. Returns the bit after it, or 0. */
static uint32_t
random_header(const Movie *m, uint8_t *header, int first, Frame *f)
{
	static Stream s;
	const Sequence *const q = &m->now.stream.sequence;
	for (int i = 0; i < 3000; i++) {
		uint32_t end;
		random_bits(header, 1000, some(3) ? 8 : some(2) ? 3 : 13);
		/* Show one of the others, or: the type, shown, resilient */
		if (first)
			header[0] = 1 << 4 | (header[0] & 15);
		else if (some(12))
			header[0] = (some(8) ? INTER_FRAME : some(4)) << 5 | (some(5) > 0) << 4 | (header[0] & 15 & (some(4) ? ~8 : 15));
		s = m->now.stream;
		if (read_frame_header(f, &s, header, 1000, &end) || f->w > 256 || f->h > 256 || is_too_large(q, f))
			continue;
		return end;
	}
	return 0;
}

/* A unit with one frame, and random data for its tiles. Returns its size, or 0. */
static uint32_t
random_unit(const Movie *m, uint8_t *unit, int first)
{
	static Frame f;
	uint8_t *const header = unit + 5;
	const uint32_t end = random_header(m, header, first, &f);
	if (!end)
		return 0;
	describe(&f);
	Writer w = { header, end };
	uint32_t at;
	if (f.existing >= 0) {
		put(&w, 1, 1);
		while (w.at & 7)
			put(&w, 0, 1);
		at = w.at >> 3;
	} else {
		at = random_tiles(&f, header, &w);
	}
	unit[0] = (f.existing >= 0 ? FRAME_HEADER : FRAME) << 3 | 2;
	for (int i = 0; i < 4; i++)
		unit[1 + i] = (at >> 7 * i & 127) | (i < 3 ? 128 : 0);
	return 5 + at;
}

/* Decode a unit. Random data doesn't end where the last symbol does, so the bits after it change until everything
 * fits. */
static int
decode_random(Movie *m, uint8_t *data, uint32_t size)
{
	static Stream before;
	before = m->now.stream;
	for (int i = 0; i < 400; i++) {
		const int status = movie_next(m, data, size);
		if (status != 422 || !m->now.tiles || !end_row(&m->now, data))
			return status;
		m->now.stream = before;
	}
	return 422;
}

/* The last unit of a stream, with new decoders that get all others first */
static void
compare_damaged(const Units *u, const uint8_t *data, uint32_t size, const char *name)
{
	Movie *const m = new_movie();
	aom_codec_ctx_t aom = new_other();
	const long before = failures;
	/* What the message says if the unit has no header */
	*what = 0;
	for (int i = 0; i < u->count; i++) {
		movie_next(m, u->data + u->starts[i], u->starts[i + 1] - u->starts[i]);
		aom_codec_decode(&aom, u->data + u->starts[i], u->starts[i + 1] - u->starts[i], 0);
	}
	const int status = movie_next(m, data, size);
	const aom_codec_err_t error = aom_codec_decode(&aom, data, size, 0);
	aom_codec_iter_t iterator = 0;
	const aom_image_t *const other = aom_codec_get_frame(&aom, &iterator);
	const char *const detail = aom_codec_error_detail(&aom) ? aom_codec_error_detail(&aom) : "";
	const int other_unit = (error == AOM_CODEC_UNSUP_BITSTREAM || error == AOM_CODEC_CORRUPT_FRAME) && !*detail && has_odd_unit(data, size);
	describe(m->now.frame);
	if (!status && !error)
		same_frame(m, other, name);
	else if (status != 415 && !status != !usual_status(error) && !other_unit && error != AOM_CODEC_MEM_ERROR && !strstr(detail, "seq_level_idx"))
		fail("%s: %d instead of %d (%s, %s; %s)", name, status, usual_status(error), aom_codec_err_to_string(error), detail, what);
	if (failures > before && failures <= 10) {
		FILE *const f = fopen(strcat(strcpy(what, name), ".obu"), "wb");
		for (int i = 0; f && i < u->count; i++) {
			fwrite("\x12", 1, 2, f);
			fwrite(u->data + u->starts[i], 1, u->starts[i + 1] - u->starts[i], f);
		}
		fwrite("\x12", 1, 2, f);
		fwrite(data, 1, size, f);
		fclose(f);
	}
	movie_close(m);
	aom_codec_destroy(&aom);
}

static void
keep(const Units *u, const char *name)
{
	FILE *const f = fopen(name, "wb");
	if (!f)
		return;
	for (int i = 0; i < u->count; i++) {
		fwrite("\x12", 1, 2, f);
		fwrite(u->data + u->starts[i], 1, u->starts[i + 1] - u->starts[i], f);
	}
	fclose(f);
}

static int frames, inter_frames, damaged;

static void
compare_random(uint8_t *data, int round, const char *seed_name)
{
	Units u = { data, { 0 }, 0 };
	Movie *const m = new_movie();
	aom_codec_ctx_t aom = new_other();
	const long before = failures;
	char name[60];
	uint32_t start = random_sequence(data, 1);
	const int known = !movie_next(m, data, start);
	for (int i = 0; i < (known ? MOST_FRAMES : 0) && failures == before; i++) {
		uint8_t *const unit = data + u.starts[i] + start;
		uint32_t size = random_unit(m, unit, !i);
		if (!size)
			break;
		static Stream old;
		old = m->now.stream;
		snprintf(name, sizeof(name), "movie-%d-%s, frame %d", round, seed_name, i);

		if (decode_random(m, unit, size)) {
			/* Some vector is too long, or the like. libaom has to see that, too. */
			if (i)
				compare_damaged(&u, unit, size, name);
			m->now.stream = old;
			i--;
			if (!some(20))
				break;
			continue;
		}
		size += start;
		start = 0;
		u.starts[i + 1] = u.starts[i] + size;
		u.count++;

		const aom_codec_err_t error = aom_codec_decode(&aom, data + u.starts[i], size, 0);
		aom_codec_iter_t iterator = 0;
		if (error == AOM_CODEC_MEM_ERROR)
			stop();
		if (error)
			fail("%s: libaom says %s, %s (%s)", name, aom_codec_err_to_string(error), aom_codec_error_detail(&aom), what);
		else if (!same_frame(m, aom_codec_get_frame(&aom, &iterator), name))
			break;
		frames++;
		inter_frames += !m->now.frame->intra;
	}
	if (failures > before && failures <= 10) {
		snprintf(name, sizeof(name), "movie-%d-%s.obu", round, seed_name);
		keep(&u, name);
	}
	movie_close(m);
	aom_codec_destroy(&aom);
	/* One bit of the last unit is another one. */
	for (int i = 0; i < 2 && u.count > 1 && failures == before; i++) {
		uint8_t *const last = data + u.starts[u.count - 1];
		const uint32_t size = u.starts[u.count] - u.starts[u.count - 1];
		damage(last, size);
		u.count--;
		snprintf(name, sizeof(name), "movie-%d-%s, damage %d", round, seed_name, i);
		compare_damaged(&u, last, some(4) ? size : some(size), name);
		u.count++;
		damaged++;
	}
}

static void
compare_file(const char *name)
{
	FILE *const f = fopen(name, "rb");
	if (!f)
		fail("%s: can't be opened", name);
	fseek(f, 0, SEEK_END);
	const uint32_t size = ftell(f);
	uint8_t *const data = malloc(size + 1);
	rewind(f);
	if (!data || fread(data, 1, size, f) != size)
		fail("%s: can't be read", name);
	fclose(f);
	aom_codec_ctx_t aom = new_other();
	Movie *const m = new_movie();
	Unit u;
	int count = 0;
	for (uint32_t at = 0, next; at < size; at = next, count++) {
		char frame[700];
		next = next_unit(data, size, at, &u);
		for (uint32_t end = next; next && next < size; next = end) {
			end = next_unit(data, size, next, &u);
			if (!end || u.type == DELIMITER)
				break;
		}
		if (!next)
			break;
		const int status = movie_next(m, data + at, next - at);
		const aom_codec_err_t error = aom_codec_decode(&aom, data + at, next - at, 0);
		aom_codec_iter_t iterator = 0;
		describe(m->now.frame);
		snprintf(frame, sizeof(frame), "%s, frame %d", name, count);
		if (getenv("SAY"))
			printf("%d: %s, resilient %d, refresh %02x, bits %d, planes %d, slots %d %d %d %d %d %d %d\n", count, what, m->now.frame->resilient, m->now.frame->refresh, m->now.sequence->bits, m->now.sequence->planes,
				m->now.frame->slots[0], m->now.frame->slots[1], m->now.frame->slots[2], m->now.frame->slots[3], m->now.frame->slots[4], m->now.frame->slots[5], m->now.frame->slots[6]);
		if (status || error)
			fail("%s: %d, %s (%s)", frame, status, aom_codec_err_to_string(error), what);
		if (status || !same_frame(m, aom_codec_get_frame(&aom, &iterator), frame))
			break;
	}
	printf("%s: %d frames\n", name, count);
	movie_close(m);
	aom_codec_destroy(&aom);
	free(data);
}

int
main(int argc, char **argv)
{
	if (argc > 1 && (argv[1][0] < '0' || argv[1][0] > '9')) {
		for (int i = 1; i < argc; i++)
			compare_file(argv[i]);
		return finish();
	}
	const int count = rounds(argc, argv, 60);
	uint8_t *const data = malloc(MOST_FRAMES * MOST_SIZE);
	for (int i = 0; i < count; i++)
		compare_random(data, i, argc > 2 ? argv[2] : "0");
	free(data);
	printf("av1-movie: %d random frames are the same, %d of them refer to others, and %d damaged ones, but not %ld with impossible coefficients, seed %lx\n",
		frames, inter_frames, damaged, wild_differences, (long) seed);
	return finish();
}
