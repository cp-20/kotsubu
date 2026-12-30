/* The headers of an AV1 stream, sections 5.3 to 5.9 of its specification */
#include <string.h>
#include "headers.h"

/* All functions here can rely on this. */
#define READS(b) (object(b, sizeof(Bits)) && (b)->size <= INT32_MAX / 8 && object((b)->data, (b)->size) && (b)->at <= (b)->size * 8)
#define READ(b) (b)->at, (b)->ended

/* The next n bits, the highest one first */
static uint32_t
read(Bits *b, int n)
PROMISE(
	needs(READS(b) && n >= 0 && n <= 32)
	writes(READ(b))
	gives(b->at >= before(b->at) && b->at <= b->size * 8)
	gives(n == 32 || returned < 1u << n)
)
{
	uint32_t value = 0;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, value, b->at, b->ended)
	{
		value <<= 1;
		if (b->at >= b->size * 8) {
			b->ended = 1;
			continue;
		}
		value |= b->data[b->at >> 3] >> (7 - (b->at & 7)) & 1;
		b->at++;
	}
	return n ? value & ~0u >> (32 - n) : 0;
}

/* A number of 7 bits with a sign, if there is one */
static int
read_change(Bits *b)
PROMISE(needs(READS(b)) writes(READ(b)) gives(b->at <= b->size * 8 && returned >= -64 && returned < 64))
{
	return read(b, 1) ? (int) (read(b, 7) ^ 64) - 64 : 0;
}

/* A number below n, with fewer bits for the first ones */
static int
read_below(Bits *b, int n)
PROMISE(
	needs(READS(b) && n >= 1 && n <= 1 << 16)
	writes(READ(b))
	gives(b->at <= b->size * 8 && returned >= 0 && returned < n)
)
{
	const int bits = 32 - __builtin_clz(n), few = (1 << bits) - n;
	int value = read(b, bits - 1);
	if (value >= few)
		value = value * 2 - few + read(b, 1);
	return value < n ? value : 0;
}

int
is_end(const uint8_t *data, uint32_t size, uint32_t at)
{
	if (at >= size * 8 || (data[at >> 3] & 0xff >> (at & 7)) != 0x80 >> (at & 7))
		return 0;
	for (uint32_t i = (at >> 3) + 1; i < size; i++)
	COUNTS(i, size)
		if (data[i])
			return 0;
	return 1;
}

uint32_t
next_unit(const uint8_t *data, uint32_t size, uint32_t at, Unit *u)
{
	const int first = data[at++];
	*u = (Unit) { .type = first >> 3 & 15, .has_layer = first >> 2 & 1 };
	if (first >> 7)
		return 0;
	if (u->has_layer) {
		if (at == size)
			return 0;
		u->time_layer = data[at] >> 5;
		u->space_layer = data[at++] >> 3 & 3;
	}
	uint64_t length = size - at;
	if (first & 2) {
		int more = 1;
		length = 0;
		for (int i = 0; i < 8 && more; i++)
		LOOP(
			writes(i, more, length, at)
			keeps(i >= 0 && i <= 8 && at <= size)
			lessens(8 - i)
		)
		{
			if (at == size)
				return 0;
			more = data[at] >> 7;
			length |= (uint64_t) (data[at++] & 127) << 7 * i;
		}
		if (more || length > size - at)
			return 0;
	}
	u->data = data + at;
	u->size = length;
	return at + length;
}

/* Section 5.5.2 */
static int
read_color(Sequence *s, Bits *b)
PROMISE(
	needs(object(s, sizeof(Sequence)) && READS(b) && s->profile <= 2)
	writes(*s, READ(b))
	gives(b->at <= b->size * 8 && (returned == 0 || returned == 422))
	gives(s->planes == 1 || s->planes == 3)
	gives(s->bits == 8 || s->bits == 10 || s->bits == 12)
	gives(s->half_w <= 1 && s->half_h <= s->half_w)
)
{
	s->bits = read(b, 1) ? s->profile == 2 && read(b, 1) ? 12 : 10 : 8;
	s->planes = s->profile != 1 && read(b, 1) ? 1 : 3;
	s->primaries = s->transfer = s->matrix = 2;
	if (read(b, 1)) {
		s->primaries = read(b, 8);
		s->transfer = read(b, 8);
		s->matrix = read(b, 8);
	}
	s->half_w = s->half_h = 1;
	if (s->planes == 1) {
		s->full_range = read(b, 1);
		return 0;
	}
	if (s->primaries == 1 && s->transfer == 13 && s->matrix == 0) {
		/* sRGB without a matrix */
		s->full_range = 1;
		s->half_w = s->half_h = 0;
		if (!s->profile || (s->profile == 2 && s->bits != 12))
			return 422;
	} else {
		s->full_range = read(b, 1);
		if (s->profile == 1) {
			s->half_w = s->half_h = 0;
		} else if (s->profile == 2) {
			s->half_w = s->bits != 12 || read(b, 1);
			s->half_h = s->bits == 12 && s->half_w && read(b, 1);
		}
		if (s->half_h)
			s->position = read(b, 2);
	}
	s->separate_v = read(b, 1);
	return s->matrix || !s->half_w ? 0 : 422;
}

/* Everything about times and layers, which short headers don't have */
static void
read_points(Sequence *s, Bits *b)
PROMISE(
	needs(object(s, sizeof(Sequence)) && READS(b))
	writes(*s, READ(b))
	gives(b->at <= b->size * 8 && s->profile == before(s->profile))
)
{
	if (read(b, 1)) {
		read(b, 32);
		read(b, 32);
		s->equal_times = read(b, 1);
		if (s->equal_times) {
			/* As many zeros as the number after the next 1 has bits */
			int zeros = 0;
			for (; zeros < 32 && !b->ended && !read(b, 1); zeros++)
			COUNTS(zeros, 32, b->at, b->ended);
			read(b, zeros);
		}
		s->model = read(b, 1);
		if (s->model) {
			s->delay_bits = read(b, 5) + 1;
			read(b, 32);
			s->removal_bits = read(b, 5) + 1;
			s->time_bits = read(b, 5) + 1;
		}
	}
	const int delays = read(b, 1);
	s->points = read(b, 5) + 1;
	for (int i = 0; i < s->points; i++)
	LOOP(
		writes(i, bytes(s->point_layers, sizeof(s->point_layers)), bytes(s->point_model, sizeof(s->point_model)), b->at, b->ended)
		keeps(i >= 0 && i <= s->points && b->at <= b->size * 8)
		lessens(s->points - i)
	)
	{
		s->point_layers[i] = read(b, 12);
		if (read(b, 5) > 7)
			read(b, 1);
		s->point_model[i] = s->model && read(b, 1);
		if (s->point_model[i]) {
			read(b, s->delay_bits);
			read(b, s->delay_bits);
			read(b, 1);
		}
		if (delays && read(b, 1))
			read(b, 4);
	}
}

/* Tools of frames that refer to others, and for pictures of screens */
static void
read_tools(Sequence *s, Bits *b)
PROMISE(
	needs(object(s, sizeof(Sequence)) && READS(b))
	writes(*s, READ(b))
	gives(b->at <= b->size * 8 && s->profile == before(s->profile) && s->w == before(s->w) && s->h == before(s->h))
)
{
	s->interintra = read(b, 1);
	s->masks = read(b, 1);
	s->warps = read(b, 1);
	s->two_filters = read(b, 1);
	const int orders = read(b, 1);
	if (orders) {
		s->distances = read(b, 1);
		s->motion_field = read(b, 1);
	}
	s->screen_tools = read(b, 1) ? 2 : read(b, 1);
	s->whole_vectors = !s->screen_tools || read(b, 1) ? 2 : read(b, 1);
	if (orders)
		s->order_bits = read(b, 3) + 1;
}

int
read_sequence(Sequence *s, const uint8_t *data, uint32_t size)
{
	Bits bits = { data, size, 0, 0 }, *const b = &bits;
	*s = (Sequence) { .points = 1, .screen_tools = 2, .whole_vectors = 2 };
	s->profile = read(b, 3);
	s->still = read(b, 1);
	s->short_header = read(b, 1);
	if (s->profile > 2 || (s->short_header && !s->still))
		return 422;
	if (s->short_header)
		read(b, 5);
	else
		read_points(s, b);
	s->w_bits = read(b, 4) + 1;
	s->h_bits = read(b, 4) + 1;
	s->w = read(b, s->w_bits) + 1;
	s->h = read(b, s->h_bits) + 1;
	if (!s->short_header && read(b, 1)) {
		s->delta_id_bits = read(b, 4) + 2;
		s->id_bits = s->delta_id_bits + read(b, 3) + 1;
		if (s->id_bits > 16)
			return 422;
	}
	s->big_squares = read(b, 1);
	s->filter_intra = read(b, 1);
	s->edge_filter = read(b, 1);
	if (!s->short_header)
		read_tools(s, b);
	s->superres = read(b, 1);
	s->cdef = read(b, 1);
	s->restoration = read(b, 1);
	const int status = read_color(s, b);
	s->grain = read(b, 1);
	return status ? status : b->ended || !is_end(data, size, b->at) ? 422 : 0;
}

int
time_between(const Sequence *s, int a, int b)
{
	if (!s->order_bits)
		return 0;
	const int half = 1 << (s->order_bits - 1), difference = a - b;
	return (difference & (half - 1)) - (difference & half);
}

/* Section 5.9.8 */
static void
read_superres(Frame *f, const Sequence *s, Bits *b)
{
	f->denominator = s->superres && read(b, 1) ? read(b, 3) + 9 : 8;
	f->coded_w = f->w;
	if (f->denominator > 8) {
		/* The specification wants at least 16 pixels, and all decoders make them. */
		const int w = (f->w * 8 + f->denominator / 2) / f->denominator, least = f->w < 16 ? f->w : 16;
		f->coded_w = w < least ? least : w;
		/* The smallest ones stay as they are. */
		if (f->coded_w == f->w)
			f->denominator = 8;
	}
	f->columns = (f->coded_w + 7) >> 3 << 1;
	f->rows = (f->h + 7) >> 3 << 1;
}

/* Sections 5.9.5 and 5.9.6 */
static int
read_size(Frame *f, const Sequence *s, Bits *b, int other)
{
	f->w = other ? read(b, s->w_bits) + 1 : s->w;
	f->h = other ? read(b, s->h_bits) + 1 : s->h;
	if (f->w > s->w || f->h > s->h)
		return 422;
	read_superres(f, s, b);
	const int render = read(b, 1);
	f->render_w = render ? read(b, 16) + 1 : f->w;
	f->render_h = render ? read(b, 16) + 1 : f->h;
	return 0;
}

/* Section 5.9.7: the size can be that of a frame which this one refers to. */
static int
read_known_size(Frame *f, const Stream *s, Bits *b)
{
	for (int i = 0; i < REFERENCES; i++)
		if (read(b, 1)) {
			const Slot *const from = &s->slots[f->slots[i]];
			f->w = from->w;
			f->h = from->h;
			f->render_w = from->render_w;
			f->render_h = from->render_h;
			read_superres(f, &s->sequence, b);
			return 0;
		}
	return read_size(f, &s->sequence, b, 1);
}

/* Among the slots that aren't used yet, and that are shown later than the current
 * frame or not: the one that is shown last or first, or -1 */
static int
find_slot(const int *orders, const uint8_t *used, int later, int last)
{
	int found = -1;
	for (int i = 0; i < SLOTS; i++) {
		if (used[i] || (orders[i] >= 0) != later)
			continue;
		if (found < 0 || (last ? orders[i] >= orders[found] : orders[i] < orders[found]))
			found = i;
	}
	return found;
}

/* Section 7.8: only two references are written, and the others follow from the
 * times. */
static int
guess_slots(Frame *f, const Stream *s, int first, int golden)
{
	/* In this order. The last three look for later frames first. */
	static const uint8_t rest[5] = { 1, 2, 4, 5, 6 };
	int orders[SLOTS], slots[REFERENCES], first_shown = 0;
	uint8_t used[SLOTS] = { 0 };
	for (int i = 0; i < SLOTS; i++) {
		orders[i] = time_between(&s->sequence, s->slots[i].order, f->order);
		if (orders[i] < orders[first_shown])
			first_shown = i;
	}
	if (orders[first] >= 0 || orders[golden] >= 0)
		return 422;
	for (int i = 0; i < REFERENCES; i++)
		slots[i] = -1;
	slots[0] = first;
	slots[3] = golden;
	used[first] = used[golden] = 1;
	for (int i = 6; i > 3; i--) {
		const int place = i == 6 ? 6 : i == 5 ? 4 : 5;
		slots[place] = find_slot(orders, used, 1, place == 6);
		if (slots[place] >= 0)
			used[slots[place]] = 1;
	}
	for (int i = 0; i < 5; i++) {
		if (slots[rest[i]] >= 0)
			continue;
		slots[rest[i]] = find_slot(orders, used, 0, 1);
		if (slots[rest[i]] >= 0)
			used[slots[rest[i]]] = 1;
	}
	for (int i = 0; i < REFERENCES; i++)
		f->slots[i] = slots[i] < 0 ? first_shown : slots[i];
	return 0;
}

/* Which frames this one refers to, and how */
static int
read_references(Frame *f, const Stream *s, Bits *b, int other_size)
{
	const Sequence *const q = &s->sequence;
	const int few = q->order_bits && read(b, 1);
	if (few) {
		const int first = read(b, 3), golden = read(b, 3);
		if (guess_slots(f, s, first, golden))
			return 422;
	}
	for (int i = 0; i < REFERENCES; i++) {
		if (!few)
			f->slots[i] = read(b, 3);
		const Slot *const slot = &s->slots[f->slots[i]];
		if (!slot->valid || slot->bits != q->bits || slot->planes != q->planes || slot->half_w != q->half_w || slot->half_h != q->half_h)
			return 422;
		if (q->id_bits && slot->id != ((f->id - read(b, q->delta_id_bits) - 1) & ((1u << q->id_bits) - 1)))
			return 422;
	}
	const int status = other_size && !f->resilient ? read_known_size(f, s, b) : read_size(f, q, b, other_size);
	if (status)
		return status;
	f->fine_vectors = !f->whole_vectors && read(b, 1);
	f->filter = read(b, 1) ? 4 : read(b, 2);
	f->switchable_motion = read(b, 1);
	f->motion_field = !f->resilient && q->motion_field && read(b, 1);
	for (int i = 0; i < REFERENCES; i++) {
		const Slot *const slot = &s->slots[f->slots[i]];
		if (2 * f->coded_w < slot->w || 2 * f->h < slot->h || f->coded_w > 16 * slot->w || f->h > 16 * slot->h)
			return 422;
		f->orders[i + 1] = slot->order;
		f->from_later[i + 1] = time_between(q, slot->order, f->order) > 0;
	}
	return 0;
}

/* The first k for which size << k reaches the target */
static int
doublings(int size, int target)
{
	int k = 0;
	for (; k < 16 && size << k < target; k++)
	COUNTS(k, 16);
	return k;
}

static int
read_more(Bits *b, int from, int most)
{
	for (; from < most && read(b, 1); from++)
	COUNTS(from, most, b->at, b->ended);
	return from;
}

/* Tiles of the same size, except for the last one */
static int
split_evenly(int *starts, int squares, int doubled, int shift, int end)
{
	const int size = (squares + (1 << doubled) - 1) >> doubled;
	int n = 0;
	for (int at = 0; n < MOST_TILES && at < squares; at += size)
		starts[n++] = at << shift;
	starts[n] = end;
	return n;
}

/* Tiles of any size. Returns how many, or 0. */
static int
read_starts(Bits *b, int *starts, int squares, int most, int shift, int end, int *widest)
{
	int n = 0, at = 0;
	for (; at < squares; n++) {
		if (n == MOST_TILES)
			return 0;
		starts[n] = at << shift;
		const int left = squares - at, size = read_below(b, left < most ? left : most) + 1;
		if (size > *widest)
			*widest = size;
		at += size;
	}
	starts[n] = end;
	return n;
}

/* Section 5.9.15 */
static int
read_tiles(Frame *f, const Sequence *s, Bits *b)
{
	const int shift = s->big_squares ? 5 : 4;
	const int across = (f->columns + (1 << shift) - 1) >> shift, down = (f->rows + (1 << shift) - 1) >> shift;
	/* At most 4096 pixels wide, and 4096x2304 large */
	const int most_w = 1024 >> shift, most_area = 1024 * 576 >> 2 * shift, area = across * down;
	const int least = doublings(most_w, across), least_all = doublings(most_area, area);
	const int least_tiles = least > least_all ? least : least_all;
	int columns, rows;
	if (read(b, 1)) {
		columns = read_more(b, least, doublings(1, across < MOST_TILES ? across : MOST_TILES));
		f->tile_columns = split_evenly(f->column_starts, across, columns, shift, f->columns);
		const int least_rows = least_tiles > columns ? least_tiles - columns : 0;
		rows = read_more(b, least_rows, doublings(1, down < MOST_TILES ? down : MOST_TILES));
		f->tile_rows = split_evenly(f->row_starts, down, rows, shift, f->rows);
	} else {
		int widest = 1, highest = 1;
		f->tile_columns = read_starts(b, f->column_starts, across, most_w, shift, f->columns, &widest);
		if (!f->tile_columns)
			return 422;
		const int most = (least_tiles ? area >> (least_tiles + 1) : area) / widest;
		f->tile_rows = read_starts(b, f->row_starts, down, most ? most : 1, shift, f->rows, &highest);
		if (!f->tile_rows)
			return 422;
		columns = doublings(1, f->tile_columns);
		rows = doublings(1, f->tile_rows);
	}
	/* If rows become wider, two tiles can't be close together. */
	int narrow = 0;
	for (int i = 0; i < f->tile_columns - 1; i++)
	LOOP(
		writes(i, narrow)
		keeps(i >= 0 && i < f->tile_columns)
		lessens(f->tile_columns - i)
	)
		narrow |= f->column_starts[i + 1] - f->column_starts[i] < 32;
	if (narrow && f->coded_w != f->w)
		return 422;
	f->tile_bits = columns + rows;
	if (f->tile_bits) {
		f->context_tile = read(b, f->tile_bits);
		f->tile_size_bytes = read(b, 2) + 1;
	}
	return f->context_tile < f->tile_columns * f->tile_rows ? 0 : 422;
}

/* Section 5.9.12 */
static void
read_steps(Frame *f, const Sequence *s, Bits *b)
{
	f->step = read(b, 8);
	f->dc_delta[0] = read_change(b);
	if (s->planes > 1) {
		const int different = s->separate_v && read(b, 1);
		f->dc_delta[1] = read_change(b);
		f->ac_delta[1] = read_change(b);
		f->dc_delta[2] = different ? read_change(b) : f->dc_delta[1];
		f->ac_delta[2] = different ? read_change(b) : f->ac_delta[1];
	}
	f->weights = read(b, 1);
	if (f->weights) {
		f->weight_level[0] = read(b, 4);
		f->weight_level[1] = read(b, 4);
		f->weight_level[2] = s->separate_v ? read(b, 4) : f->weight_level[1];
	}
}

/* Section 5.9.14 */
static void
read_segments(Frame *f, Bits *b)
{
	static const uint8_t bits[FEATURES] = { 8, 6, 6, 6, 6, 3, 0, 0 }, most[FEATURES] = { 255, 63, 63, 63, 63, 7, 0, 0 };
	Carried *const c = &f->carried;
	f->segments = read(b, 1);
	if (!f->segments) {
		memset(c->features, 0, sizeof(c->features));
		memset(c->values, 0, sizeof(c->values));
		return;
	}
	int values = 1;
	f->segment_map = 1;
	if (f->primary >= 0) {
		f->segment_map = read(b, 1);
		f->segment_prediction = f->segment_map && read(b, 1);
		values = read(b, 1);
	}
	for (int i = 0; i < SEGMENTS; i++) {
		for (int j = 0; j < FEATURES && values; j++) {
			int value = 0;
			const int on = read(b, 1);
			if (on) {
				value = read(b, bits[j] + (j < 5));
				if (j < 5)
					value = (value ^ 1 << bits[j]) - (1 << bits[j]);
				value = value > most[j] ? most[j] : value < -most[j] ? -most[j] : value;
			}
			c->features[i] = (c->features[i] & ~(1 << j)) | on << j;
			c->values[i][j] = value;
		}
		if (c->features[i])
			f->last_segment = i;
		f->segment_first |= c->features[i] >> SEGMENT_REFERENCE != 0;
	}
}

/* Sections 5.9.17 and 5.9.18: steps and filters that change inside of the frame */
static void
read_deltas(Frame *f, Bits *b)
{
	f->delta_step = f->step && read(b, 1);
	if (!f->delta_step)
		return;
	f->delta_step_shift = read(b, 2);
	f->delta_level = !f->copies && read(b, 1);
	if (f->delta_level) {
		f->delta_level_shift = read(b, 2);
		f->delta_levels = read(b, 1);
	}
}

/* Which segments lose nothing */
static void
find_lossless(Frame *f)
{
	int deltas = 0;
	for (int i = 0; i < 3; i++)
		deltas |= f->dc_delta[i] | f->ac_delta[i];
	f->all_lossless = 1;
	for (int i = 0; i < SEGMENTS; i++) {
		int step = f->step;
		if (f->carried.features[i] & 1 << SEGMENT_STEP)
			step += f->carried.values[i][SEGMENT_STEP];
		f->lossless[i] = step <= 0 && !deltas;
		f->all_lossless &= f->lossless[i];
	}
}

static const int8_t first_deltas[8] = { 1, 0, 0, 0, -1, 0, -1, -1 };

/* Section 5.9.11 */
static void
read_levels(Frame *f, const Sequence *s, Bits *b)
{
	Carried *const c = &f->carried;
	if (f->all_lossless || f->copies) {
		memcpy(c->reference_deltas, first_deltas, 8);
		memset(c->mode_deltas, 0, 2);
		return;
	}
	f->levels[0] = read(b, 6);
	f->levels[1] = read(b, 6);
	if (s->planes > 1 && (f->levels[0] || f->levels[1])) {
		f->levels[2] = read(b, 6);
		f->levels[3] = read(b, 6);
	}
	f->sharpness = read(b, 3);
	f->level_deltas = read(b, 1);
	if (!f->level_deltas || !read(b, 1))
		return;
	for (int i = 0; i < 8; i++)
		if (read(b, 1))
			c->reference_deltas[i] = (int) (read(b, 7) ^ 64) - 64;
	for (int i = 0; i < 2; i++)
		if (read(b, 1))
			c->mode_deltas[i] = (int) (read(b, 7) ^ 64) - 64;
}

/* Section 5.9.19. A strength has the primary one in its upper bits. */
static void
read_cdef(Frame *f, const Sequence *s, Bits *b)
{
	f->cdef = s->cdef && !f->all_lossless && !f->copies;
	if (!f->cdef)
		return;
	f->damping = read(b, 2) + 3;
	f->cdef_bits = read(b, 2);
	int any = 0;
	for (int i = 0; i < 1 << f->cdef_bits; i++) {
		f->luma_strength[i] = read(b, 6);
		f->chroma_strength[i] = s->planes > 1 ? read(b, 6) : 0;
		any |= f->luma_strength[i] | f->chroma_strength[i];
	}
	/* Which one a block uses is written also if all of them are 0. */
	f->cdef = any ? 2 : 1;
}

/* Section 5.9.20 */
static void
read_restoration(Frame *f, const Sequence *s, Bits *b)
{
	static const uint8_t kinds[4] = { NOT_RESTORED, SWITCHABLE, WIENER, GUIDED };
	if ((f->all_lossless && f->coded_w == f->w) || f->copies || !s->restoration)
		return;
	int any = 0, chroma = 0;
	for (int i = 0; i < s->planes; i++) {
		f->restoration[i] = kinds[read(b, 2)];
		any |= f->restoration[i];
		if (i)
			chroma |= f->restoration[i];
	}
	if (!any)
		return;
	int shift = read(b, 1);
	if (s->big_squares)
		shift++;
	else if (shift)
		shift += read(b, 1);
	f->unit_shift[0] = 6 + shift;
	f->unit_shift[1] = f->unit_shift[2] = 6 + shift - (s->half_h && chroma && read(b, 1));
}

/* Section 5.9.22: the two closest frames that blocks without own data are made of */
static void
find_skip_references(Frame *f, const Sequence *s)
{
	int before = -1, after = -1;
	if (f->intra || !f->choose_references || !s->order_bits)
		return;
	for (int i = 0; i < REFERENCES; i++) {
		const int order = f->orders[i + 1], from_now = time_between(s, order, f->order);
		if (from_now < 0 && (before < 0 || time_between(s, order, f->orders[before + 1]) > 0))
			before = i;
		else if (from_now > 0 && (after < 0 || time_between(s, order, f->orders[after + 1]) < 0))
			after = i;
	}
	if (before < 0)
		return;
	if (after < 0)
		/* The second closest one before */
		for (int i = 0; i < REFERENCES; i++) {
			const int order = f->orders[i + 1];
			if (time_between(s, order, f->orders[before + 1]) < 0 && (after < 0 || time_between(s, order, f->orders[after + 1]) > 0))
				after = i;
		}
	if (after < 0)
		return;
	f->skip_references[0] = 1 + (before < after ? before : after);
	f->skip_references[1] = 1 + (before < after ? after : before);
}

/* Section 5.9.27 and 5.9.28: a number below n that is probably close to r */
static int
read_near(Bits *b, int n, int r)
{
	int more = 0, from = 0, bits = 3, value;
	for (;;) {
		bits = more ? 2 + more : 3;
		if (n <= from + (3 << bits)) {
			value = from + read_below(b, n - from);
			break;
		}
		if (!read(b, 1)) {
			value = from + read(b, bits);
			break;
		}
		more++;
		from += 1 << bits;
	}
	const int up = 2 * r <= n, center = up ? r : n - 1 - r;
	if (value <= 2 * center)
		value = value & 1 ? center - (value + 1) / 2 : center + value / 2;
	return up ? value : n - 1 - value;
}

/* Section 5.9.25 */
static int
read_parameter(Bits *b, int i, int only_moved, int fine, int old)
{
	int range = 12, precision = 15;
	if (i < 2) {
		range = only_moved ? 9 - !fine : 12;
		precision = only_moved ? 3 - !fine : 6;
	}
	const int shift = 16 - precision, one = i % 3 == 2 ? 1 << precision : 0, most = 1 << range;
	const int near = (old >> shift) - one;
	return (read_near(b, 2 * most + 1, near + most) - most + one) * (1 << shift);
}

/* Section 5.9.24 */
static void
read_motion(Frame *f, Bits *b, const int32_t (*old)[6])
{
	for (int i = 0; i < 8; i++)
		for (int j = 0; j < 6; j++)
			f->carried.motion[i][j] = j % 3 == 2 ? 1 << 16 : 0;
	if (f->intra)
		return;
	for (int i = 1; i < 8; i++) {
		int32_t *const m = f->carried.motion[i];
		const int type = !read(b, 1) ? NOT_MOVED : read(b, 1) ? TURNED : read(b, 1) ? MOVED : SHEARED;
		f->motion_type[i] = type;
		if (type >= TURNED) {
			m[2] = read_parameter(b, 2, 0, f->fine_vectors, old[i][2]);
			m[3] = read_parameter(b, 3, 0, f->fine_vectors, old[i][3]);
			m[4] = type == SHEARED ? read_parameter(b, 4, 0, f->fine_vectors, old[i][4]) : -m[3];
			m[5] = type == SHEARED ? read_parameter(b, 5, 0, f->fine_vectors, old[i][5]) : m[2];
		}
		if (type >= MOVED) {
			m[0] = read_parameter(b, 0, type == MOVED, f->fine_vectors, old[i][0]);
			m[1] = read_parameter(b, 1, type == MOVED, f->fine_vectors, old[i][1]);
		}
	}
}

static int
read_grain_points(Grain *g, Bits *b, int plane, int most)
{
	const int count = read(b, 4);
	if (count > most)
		return 422;
	g->counts[plane] = count;
	for (int i = 0; i < count; i++) {
		g->points[plane][i][0] = read(b, 8);
		g->points[plane][i][1] = read(b, 8);
		if (i && g->points[plane][i][0] <= g->points[plane][i - 1][0])
			return 422;
	}
	return 0;
}

/* Section 5.9.30 */
static int
read_grain(Frame *f, const Stream *s, Bits *b)
{
	const Sequence *const q = &s->sequence;
	Grain *const g = &f->grain;
	*g = (Grain) { 0 };
	if (!q->grain || (!f->shown && !f->showable) || !read(b, 1))
		return 0;
	const int seed = read(b, 16);
	if (f->type == INTER_FRAME && !read(b, 1)) {
		const int from = read(b, 3);
		int known = 0;
		for (int i = 0; i < REFERENCES; i++)
			known |= f->slots[i] == from;
		if (!known)
			return 422;
		*g = s->slots[from].grain;
		g->seed = seed;
		return 0;
	}
	g->on = 1;
	g->seed = seed;
	if (read_grain_points(g, b, 0, 14))
		return 422;
	g->from_luma = q->planes > 1 && read(b, 1);
	if (q->planes > 1 && !g->from_luma && (!q->half_h || g->counts[0])) {
		if (read_grain_points(g, b, 1, 10) || read_grain_points(g, b, 2, 10))
			return 422;
		if (q->half_h && !g->counts[1] != !g->counts[2])
			return 422;
	}
	g->scaling_shift = read(b, 2) + 8;
	g->lag = read(b, 2);
	const int count = 2 * g->lag * (g->lag + 1);
	if (g->counts[0])
		for (int i = 0; i < count; i++)
			g->luma[i] = (int) read(b, 8) - 128;
	for (int plane = 0; plane < 2; plane++)
		if (g->from_luma || g->counts[1 + plane])
			for (int i = 0; i < count + (g->counts[0] > 0); i++)
				g->chroma[plane][i] = (int) read(b, 8) - 128;
	g->coefficient_shift = read(b, 2) + 6;
	g->scale_shift = read(b, 2);
	for (int plane = 0; plane < 2; plane++)
		if (g->counts[1 + plane]) {
			g->mult[plane] = read(b, 8);
			g->luma_mult[plane] = read(b, 8);
			g->offset[plane] = read(b, 9);
		}
	g->overlap = read(b, 1);
	g->narrow_range = read(b, 1);
	return 0;
}

/* Which slots are too old for the number of the new frame */
static void
drop_old_slots(Stream *s, uint32_t id)
{
	const uint32_t all = 1u << s->sequence.id_bits, close = 1u << s->sequence.delta_id_bits;
	for (int i = 0; i < SLOTS; i++) {
		const uint32_t old = s->slots[i].id;
		if (id > close ? old > id || old < id - close : old > id && old < all + id - close)
			s->slots[i].valid = 0;
	}
}

/* When which layers can be forgotten. Nobody needs it. */
static void
skip_removal_times(const Stream *s, Bits *b)
{
	const Sequence *const q = &s->sequence;
	if (!q->model || !read(b, 1))
		return;
	for (int i = 0; i < q->points; i++) {
		const int layers = q->point_layers[i];
		if (q->point_model[i] && (!layers || layers >> s->time_layer & layers >> (s->space_layer + 8) & 1))
			read(b, q->removal_bits);
	}
}

/* Everything up to the size. *other_size tells if it isn't the one of the
 * sequence. */
static int
read_start(Frame *f, Stream *s, Bits *b, int *other_size)
{
	const Sequence *const q = &s->sequence;
	f->type = KEY_FRAME;
	f->shown = f->resilient = 1;
	if (!q->short_header) {
		if (read(b, 1)) {
			f->existing = read(b, 3);
			if (q->model && !q->equal_times)
				read(b, q->time_bits);
			const Slot *const slot = &s->slots[f->existing];
			if ((q->id_bits && read(b, q->id_bits) != slot->id) || !slot->valid || !slot->showable)
				return 422;
			f->type = slot->type;
			f->refresh = f->type == KEY_FRAME ? 255 : 0;
			f->grain = slot->grain;
			return 0;
		}
		f->type = read(b, 2);
		f->shown = read(b, 1);
		if (f->shown && q->model && !q->equal_times)
			read(b, q->time_bits);
		f->showable = f->shown ? f->type != KEY_FRAME : read(b, 1);
		f->resilient = f->type == SWITCH_FRAME || (f->type == KEY_FRAME && f->shown) || read(b, 1);
	}
	f->intra = f->type == KEY_FRAME || f->type == INTRA_FRAME;
	const int new = f->type == KEY_FRAME && f->shown;
	if (q->still && !new)
		return 422;
	for (int i = 0; i < SLOTS && new; i++) {
		s->slots[i].valid = 0;
		s->slots[i].order = 0;
	}
	f->fixed_odds = read(b, 1);
	f->screen_tools = q->screen_tools == 2 ? read(b, 1) : q->screen_tools;
	if (f->screen_tools)
		f->whole_vectors = q->whole_vectors == 2 ? read(b, 1) : q->whole_vectors;
	if (f->intra)
		f->whole_vectors = 1;
	if (q->id_bits) {
		f->id = read(b, q->id_bits);
		drop_old_slots(s, f->id);
		s->id = f->id;
	}
	*other_size = f->type == SWITCH_FRAME || (!q->short_header && read(b, 1));
	f->order = read(b, q->order_bits);
	f->primary = f->intra || f->resilient ? 7 : read(b, 3);
	skip_removal_times(s, b);
	f->refresh = new || f->type == SWITCH_FRAME ? 255 : read(b, 8);
	if (f->type == INTRA_FRAME && f->refresh == 255)
		return 422;
	if ((!f->intra || f->refresh != 255) && f->resilient)
		for (int i = 0; i < SLOTS && q->order_bits; i++) {
			const uint32_t order = read(b, q->order_bits);
			if (order == s->slots[i].order)
				continue;
			/* That frame was lost. */
			s->slots[i].valid = 0;
			s->slots[i].order = order;
		}
	return 0;
}

/* Section 5.9.2 */
int
read_frame_header(Frame *f, Stream *s, const uint8_t *data, uint32_t size, uint32_t *end)
{
	const Sequence *const q = &s->sequence;
	Bits bits = { data, size, 0, 0 }, *const b = &bits;
	int other_size = 0;
	*end = 0;
	*f = (Frame) { .existing = -1 };
	int status = read_start(f, s, b, &other_size);
	*end = b->at;
	if (status || f->existing >= 0)
		return status ? status : b->ended ? 422 : 0;
	if (f->intra) {
		status = read_size(f, q, b, other_size);
		f->copies = f->screen_tools && f->coded_w == f->w && read(b, 1);
	} else {
		status = read_references(f, s, b, other_size);
	}
	if (status)
		return status;
	f->keep_odds = q->short_header || f->fixed_odds || read(b, 1);
	Carried first = { 0 };
	memcpy(first.reference_deltas, first_deltas, 8);
	for (int i = 0; i < 8; i++)
		first.motion[i][2] = first.motion[i][5] = 1 << 16;
	const Carried *from = &first;
	if (f->primary < REFERENCES) {
		f->primary = f->slots[f->primary];
		from = &s->slots[f->primary].carried;
	} else {
		f->primary = -1;
	}
	f->carried = *from;
	status = read_tiles(f, q, b);
	if (status)
		return status;
	read_steps(f, q, b);
	read_segments(f, b);
	read_deltas(f, b);
	find_lossless(f);
	if (f->all_lossless && f->delta_step)
		return 422;
	read_levels(f, q, b);
	read_cdef(f, q, b);
	read_restoration(f, q, b);
	f->choose_size = !f->all_lossless && read(b, 1);
	f->choose_references = !f->intra && read(b, 1);
	find_skip_references(f, q);
	f->skip_modes = f->skip_references[0] && read(b, 1);
	f->warps = !f->intra && !f->resilient && q->warps && read(b, 1);
	f->few_kinds = read(b, 1);
	read_motion(f, b, from->motion);
	status = read_grain(f, s, b);
	*end = b->at;
	return b->ended ? 422 : status;
}

void
keep_frame(Stream *s, const Frame *f)
{
	const Sequence *const q = &s->sequence;
	Slot new = {
		.valid = 1, .type = f->type, .showable = f->showable, .bits = q->bits, .half_w = q->half_w, .half_h = q->half_h, .planes = q->planes,
		.order = f->order, .id = f->id, .w = f->w, .h = f->h, .coded_w = f->coded_w, .render_w = f->render_w, .render_h = f->render_h,
		.columns = f->columns, .rows = f->rows, .carried = f->carried, .grain = f->grain
	};
	memcpy(new.orders, f->orders, 8);
	if (f->existing >= 0) {
		/* A key frame that is shown later, but only once */
		new = s->slots[f->existing];
		new.showable = 0;
	}
	for (int i = 0; i < SLOTS; i++)
		if (f->refresh >> i & 1)
			s->slots[i] = new;
}
