/* Reads the units that describe a stream. Numbers beyond their limits make a unit
 * useless, so all others can rely on the limits. */
#include <string.h>
#include "headers.h"
#include "tables.h"

/* Samples with more bits need wider numbers in between. */
enum { MOST_BITS = 14 };

/* The logarithm of a number, rounded up */
static int
bits_for(uint32_t n)
{
	return n > 1 ? 32 - __builtin_clz(n - 1) : 0;
}

/* Section 7.3.3: the profile, and after it, the level, also of parts of a stream. Returns its number. */
static int
read_profile(Bits *b, int layers)
{
	const int profile = take(b, 8) & 31;
	skip(b, 88);
	const uint32_t known = layers > 1 ? take(b, 16) : 0;
	for (int i = 0; i < layers - 1; i++)
		skip(b, 88 * (known >> (15 - 2 * i) & 1) + 8 * (known >> (14 - 2 * i) & 1));
	return profile;
}

/* Table 7-6 */
static const uint8_t usual_factors[2][64] = {
	{
		16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 16, 17, 16, 17, 18, 17, 18, 18, 17, 18, 21, 19, 20, 21, 20, 19, 21, 24, 22, 22, 24,
		24, 22, 22, 24, 25, 25, 27, 30, 27, 25, 25, 29, 31, 35, 35, 31, 29, 36, 41, 44, 41, 36, 47, 54, 54, 47, 65, 70, 65, 88, 88, 115
	}, {
		16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 20, 20, 20, 24, 24, 24, 24,
		24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 28, 28, 28, 28, 28, 28, 33, 33, 33, 33, 33, 41, 41, 41, 41, 54, 54, 54, 71, 71, 91
	}
};

/* The factors of a plane for one size: 4 x 4 << size, from their list */
static void
spread_factors(Factors *f, int size, int plane, const uint8_t list[64], int first)
{
	for (int i = 0; i < 64; i++)
		f->largest = list[i] > f->largest ? list[i] : f->largest;
	f->largest = first > f->largest ? first : f->largest;
	if (!size) {
		for (int i = 0; i < 16; i++)
			f->by_4[plane][level_place(hevc_scan_4[0][i] & 3, hevc_scan_4[0][i] >> 2)] = list[i];
		return;
	}
	for (int i = 0; i < 64; i++) {
		const int x = hevc_scan_8[i] & 7, y = hevc_scan_8[i] >> 3;
		if (size == 1)
			f->by_8[plane][(y >> 2) * 32 + (x >> 2) * 16 + level_place(x & 3, y & 3)] = list[i];
		else if (size == 2) {
			uint8_t *const p = f->by_16[plane] + (y >> 1) * 64 + (x >> 1) * 16;
			for (int j = 0; j < 4; j++)
				p[level_place((x & 1) * 2 + (j & 1), (y & 1) * 2 + (j >> 1))] = list[i];
		} else
			f->by_32[plane][y * 8 + x] = list[i];
	}
	if (size == 2)
		f->by_16[plane][0] = first;
	if (size == 3)
		f->first_32[plane] = first;
}

/* The lists that are used if there are no others */
static void
usual(Factors *f)
{
	uint8_t flat[64];
	memset(flat, 16, 64);
	for (int plane = 0; plane < 3; plane++)
		for (int size = 0; size < 4; size++)
			spread_factors(f, size, plane, size ? usual_factors[0] : flat, 16);
}

/* Section 7.3.4. There are lists for blocks that are predicted from other
 * pictures too. */
static void
read_factors(Bits *b, Factors *f)
{
	uint8_t lists[6][64], first[6];
	for (int size = 0; size < 4; size++) {
		const int count = size ? 64 : 16, step = size == 3 ? 3 : 1;
		for (int i = 0; i < 6; i += step) {
			if (!take(b, 1)) {
				const int back = number(b, i / step) * step;
				first[i] = back ? first[i - back] : 16;
				if (back)
					memcpy(lists[i], lists[i - back], 64);
				else if (size)
					memcpy(lists[i], usual_factors[i / 3], 64);
				else
					memset(lists[i], 16, 64);
			} else {
				int next = first[i] = size > 1 ? signed_number(b, -7, 247) + 8 : 8;
				for (int j = 0; j < count; j++)
					lists[i][j] = next = (next + signed_number(b, -128, 127)) & 255;
				for (int j = count; j < 64; j++)
					lists[i][j] = 0;
			}
			if (i < 3)
				spread_factors(f, size, i, lists[i], first[i]);
			/* Large blocks of colors have the factors of smaller ones. */
			if (i < 3 && size == 2)
				spread_factors(f, 3, i, lists[i], first[i]);
		}
	}
}

/* Section 7.3.7. `sets` are the ones before, and the header of a slice can
 * choose one of them. */
static void
read_references(Bits *b, const Sequence *s, References *set, int before, int in_slice)
{
	memset(set, 0, sizeof *set);
	if (before && take(b, 1)) {
		const int back = in_slice ? number(b, before - 1) + 1 : 1;
		const References *const other = s->references + before - back;
		const int negative = take(b, 1), change = (number(b, 32767) + 1) * (negative ? -1 : 1);
		const int count = other->count[0] + other->count[1];
		uint32_t kept = 0;
		for (int i = 0; i <= count; i++)
			if (take(b, 1) || take(b, 1))
				kept |= 1u << i;
		/* First those before the picture, then those after it, the closest first */
		for (int side = 0; side < 2; side++) {
			const int sign = side ? 1 : -1, first = side ? 0 : other->count[0];
			int n = 0;
			for (int i = other->count[!side] - 1; i >= 0; i--) {
				const int distance = other->distance[!side][i] + change;
				if (distance * sign > 0 && kept >> (first + i) & 1 && n < 16)
					set->distance[side][n++] = distance;
			}
			if (change * sign > 0 && kept >> count & 1 && n < 16)
				set->distance[side][n++] = change;
			for (int i = 0; i < other->count[side]; i++) {
				const int distance = other->distance[side][i] + change;
				if (distance * sign > 0 && kept >> ((side ? other->count[0] : 0) + i) & 1 && n < 16)
					set->distance[side][n++] = distance;
			}
			set->count[side] = n;
		}
		return;
	}
	int count[2];
	count[0] = number(b, 16);
	count[1] = number(b, 16);
	if (count[0] + count[1] > s->buffered) {
		b->wrong = 1;
		return;
	}
	for (int side = 0; side < 2; side++) {
		int last = 0;
		for (int i = 0; i < count[side]; i++) {
			last += number(b, 32767) + 1;
			if (last > 32768 - side)
				b->wrong = 1;
			set->distance[side][i] = side ? last : -last;
			take(b, 1);
		}
		set->count[side] = count[side];
	}
}

/* Section E.2.2 */
static void
skip_timing(Bits *b, int layers)
{
	const int kinds = take(b, 1) + take(b, 1);
	int parts = 0;
	if (kinds) {
		parts = take(b, 1);
		skip(b, 19 * parts);
		skip(b, 8 + 4 * parts + 15);
	}
	for (int i = 0; i < layers; i++) {
		const int fixed = take(b, 1) || take(b, 1);
		int low = 0, count = 0;
		if (fixed)
			number(b, ANY);
		else
			low = take(b, 1);
		if (!low)
			count = number(b, 31);
		for (int j = 0; j < kinds * (count + 1); j++) {
			for (int k = 0; k < 2 + 2 * parts; k++)
				number(b, ANY);
			take(b, 1);
		}
	}
}

/* Section E.2.1 */
static void
read_usability(Bits *b, Sequence *s, int layers)
{
	if (take(b, 1) && take(b, 8) == 255)
		skip(b, 32);
	if (take(b, 1))
		take(b, 1);
	if (take(b, 1)) {
		take(b, 3);
		s->full_range = take(b, 1);
		if (take(b, 1))
			for (int i = 0; i < 3; i++)
				s->colors[i] = take(b, 8);
	}
	if (take(b, 1)) {
		number(b, ANY);
		number(b, ANY);
	}
	take(b, 3);
	if (take(b, 1))
		for (int i = 0; i < 4; i++)
			number(b, ANY);
	if (take(b, 1)) {
		skip(b, 64);
		if (take(b, 1))
			number(b, ANY);
		if (take(b, 1))
			skip_timing(b, layers);
	}
	if (take(b, 1)) {
		take(b, 3);
		for (int i = 0; i < 5; i++)
			number(b, ANY);
	}
}

/* Section 7.3.2.2 */
int
hevc_sequence(Sequence *s, const uint8_t *unit, uint32_t size, int *id)
{
	Bits bits = bits_of(unit, size), *const b = &bits;
	memset(s, 0, sizeof *s);
	skip(b, 16 + 4);
	const int layers = take(b, 3) + 1;
	b->wrong |= layers > 7;
	take(b, 1);
	/* The profiles 9 and 11 are for pictures of screens, with tools that this decoder doesn't have. */
	const int profile = read_profile(b, layers);
	*id = number(b, SEQUENCES - 1);
	s->chroma = number(b, 3);
	s->half_w = s->chroma == 1 || s->chroma == 2;
	s->half_h = s->chroma == 1;
	s->separate_planes = s->chroma == 3 && take(b, 1);
	s->unknown = s->separate_planes;
	s->w = number(b, 65535);
	s->h = number(b, 65535);
	if (take(b, 1))
		for (int i = 0; i < 4; i++)
			s->hidden[i] = number(b, 65535) << (i < 2 ? s->half_w : s->half_h);
	for (int i = 0; i < 2; i++)
		s->bits[i] = 8 + number(b, 8);
	s->unknown |= s->bits[0] > MOST_BITS || s->bits[1] > MOST_BITS;
	s->count_bits = 4 + number(b, 12);
	for (int i = take(b, 1) ? 0 : layers - 1; i < layers; i++) {
		s->buffered = number(b, 15) + 1;
		number(b, s->buffered);
		number(b, ANY);
	}
	s->min_block = 3 + number(b, 3);
	s->block = s->min_block + number(b, 6 - s->min_block);
	s->min_transform = 2 + number(b, 3);
	s->max_transform = s->min_transform + number(b, 5 - s->min_transform);
	const int depths = s->block > s->min_transform ? s->block - s->min_transform : 0;
	number(b, depths);
	s->depth = number(b, depths);
	s->factors = take(b, 1);
	if (s->factors) {
		if (take(b, 1))
			read_factors(b, &s->factor);
		else
			usual(&s->factor);
	}
	take(b, 1);
	s->sao = take(b, 1);
	s->raw = take(b, 1);
	if (s->raw) {
		const int most = s->block < 5 ? s->block : 5;
		s->raw_bits[0] = take(b, 4) + 1;
		s->raw_bits[1] = take(b, 4) + 1;
		s->min_raw = 3 + number(b, most - 3);
		s->max_raw = s->min_raw + number(b, most - s->min_raw);
		s->raw_unfiltered = take(b, 1);
		b->wrong |= s->raw_bits[0] > s->bits[0] || s->raw_bits[1] > s->bits[1];
	}
	s->reference_sets = number(b, 64);
	for (int i = 0; i < s->reference_sets && !b->wrong; i++)
		read_references(b, s, s->references + i, i, 0);
	s->long_references = take(b, 1);
	if (s->long_references) {
		s->long_sets = number(b, 32);
		for (int i = 0; i < s->long_sets; i++)
			take(b, s->count_bits + 1);
	}
	s->motion = take(b, 1);
	s->strong_smoothing = take(b, 1);
	s->colors[0] = s->colors[1] = s->colors[2] = 2;
	if (take(b, 1))
		read_usability(b, s, layers);
	if (take(b, 1)) {
		const uint32_t extensions = take(b, 8);
		/* Without such a profile, this bit means nothing. */
		s->unknown |= (profile == 9 || profile == 11) && extensions >> 4 & 1;
		if (extensions >> 7) {
			s->rotates = take(b, 1);
			s->skip_context = take(b, 1);
			s->straight = take(b, 1);
			take(b, 1);
			/* More bits between both steps of a transform make no difference for up to 9 bits. */
			s->unknown |= take(b, 1) && (s->bits[0] > 9 || s->bits[1] > 9);
			s->smooth_never = take(b, 1);
			take(b, 1);
			s->adapts = take(b, 1);
			s->aligns = take(b, 1);
		}
	}
	/* The smallest blocks have to fit into the picture, and transforms into them. */
	const int rest = (1 << s->min_block) - 1, side = (1 << s->block) - 1;
	if (b->wrong || !s->w || !s->h || ((s->w | s->h) & rest) || s->block < 4 || s->max_transform > s->block || s->min_transform >= s->min_block
		|| s->hidden[0] + s->hidden[1] >= s->w || s->hidden[2] + s->hidden[3] >= s->h)
		return 0;
	s->across = (s->w + side) >> s->block;
	s->down = (s->h + side) >> s->block;
	if (s->separate_planes)
		s->chroma = s->half_w = s->half_h = 0;
	return 1;
}

int
hevc_picture_ids(const uint8_t *unit, uint32_t size, int *id, int *sequence)
{
	Bits b = bits_of(unit, size);
	skip(&b, 16);
	*id = number(&b, PICTURES - 1);
	*sequence = number(&b, SEQUENCES - 1);
	return !b.wrong;
}

/* Where the tiles start, section 6.5.1 */
static void
read_tiles(Bits *b, int even, uint16_t *starts, int count, int whole)
{
	int at = 0;
	for (int i = 0; i < count; i++) {
		starts[i] = at;
		if (even)
			at = (i + 1) * whole / count;
		else if (i < count - 1) {
			at += number(b, ANY) + 1;
			if (at >= whole) {
				b->wrong = 1;
				at = whole - 1;
			}
		}
	}
	starts[count] = whole;
}

/* Section 7.3.2.3.2 */
static void
read_range_extension(Bits *b, Picture *p, const Sequence *s)
{
	if (p->skips_transform) {
		const int more = number(b, ANY), most = s->max_transform - 2;
		p->max_skip = 2 + (more < most ? more : most);
	}
	p->cross = take(b, 1);
	p->offset_lists = take(b, 1);
	b->wrong |= (p->cross && s->chroma != 3) || (p->offset_lists && !s->chroma);
	if (p->offset_lists) {
		p->offset_size = s->block - number(b, s->block - s->min_block);
		p->offset_lists = number(b, 5) + 1;
		for (int i = 0; i < p->offset_lists; i++)
			for (int plane = 0; plane < 2; plane++)
				p->list_offsets[plane][i] = signed_number(b, -12, 12);
	}
	for (int i = 0; i < 2; i++)
		p->sao_shift[i] = number(b, s->bits[i] > 10 ? s->bits[i] - 10 : 0);
}

/* Section 7.3.2.3 */
int
hevc_picture(Picture *p, const Sequence *s, const uint8_t *unit, uint32_t size)
{
	Bits bits = bits_of(unit, size), *const b = &bits;
	memset(p, 0, sizeof *p);
	skip(b, 16);
	number(b, PICTURES - 1);
	p->sequence = number(b, SEQUENCES - 1);
	p->dependent_slices = take(b, 1);
	p->output_flag = take(b, 1);
	p->extra_bits = take(b, 3);
	p->hides_signs = take(b, 1);
	take(b, 1);
	number(b, 15);
	number(b, 15);
	p->qp = 26 + signed_number(b, -26 - 6 * (s->bits[0] - 8), 25);
	take(b, 1);
	p->skips_transform = take(b, 1);
	p->max_skip = 2;
	p->delta_qp = take(b, 1);
	p->delta_qp_size = s->block - (p->delta_qp ? (int) number(b, s->block - s->min_block) : 0);
	for (int i = 0; i < 2; i++)
		p->offsets[i] = signed_number(b, -12, 12);
	p->slice_offsets = take(b, 1);
	take(b, 2);
	p->bypass = take(b, 1);
	p->tiles = take(b, 1);
	p->sync = take(b, 1);
	p->columns = p->rows = 1;
	int even = 1;
	if (p->tiles) {
		p->columns = 1 + number(b, (s->across < COLUMNS ? s->across : COLUMNS) - 1);
		p->rows = 1 + number(b, (s->down < ROWS ? s->down : ROWS) - 1);
		even = take(b, 1);
	}
	read_tiles(b, even, p->column, p->columns, s->across);
	read_tiles(b, even, p->row, p->rows, s->down);
	p->across_tiles = p->tiles && take(b, 1);
	p->across_slices = take(b, 1);
	if (take(b, 1)) {
		p->filter_override = take(b, 1);
		p->unfiltered = take(b, 1);
		if (!p->unfiltered) {
			p->beta = 2 * signed_number(b, -6, 6);
			p->tc = 2 * signed_number(b, -6, 6);
		}
	}
	if (take(b, 1)) {
		b->wrong |= !s->factors;
		read_factors(b, &p->factor);
	} else
		p->factor = s->factor;
	take(b, 1);
	number(b, s->block - 2);
	p->slice_extension = take(b, 1);
	if (take(b, 1)) {
		const uint32_t extensions = take(b, 8);
		if (extensions >> 7)
			read_range_extension(b, p, s);
		p->unknown = (extensions & 63) > 0;
	}
	return !b->wrong;
}

/* Section 7.3.6.1 */
int
hevc_slice(Slice *slice, const Sequence *s, const Picture *p, const uint8_t *unit, uint32_t size)
{
	Bits bits = bits_of(unit, size), *const b = &bits;
	const int kind = unit_kind(unit);
	skip(b, 16);
	const int first = take(b, 1);
	if (kind >= UNIT_IRAP && kind <= UNIT_IRAP_LAST)
		take(b, 1);
	number(b, PICTURES - 1);
	const int dependent = !first && p->dependent_slices && take(b, 1);
	const int address = first ? 0 : take(b, bits_for(s->across * s->down));
	if (address >= s->across * s->down || (dependent && (!address || !slice->known)))
		return 0;
	Slice new = { .known = 1 };
	if (dependent)
		new = *slice;
	new.address = address;
	new.dependent = dependent;
	if (!dependent) {
		new.start = address;
		take(b, p->extra_bits);
		/* Pictures that are images can only refer to themselves. */
		const int refers = number(b, 2) != 2;
		if (refers) {
			slice->refers = !b->wrong;
			return 0;
		}
		if (p->output_flag)
			take(b, 1);
		if (s->separate_planes)
			take(b, 2);
		if (kind != UNIT_IDR && kind != UNIT_IDR_LAST) {
			take(b, s->count_bits);
			if (!take(b, 1)) {
				References set;
				read_references(b, s, &set, s->reference_sets, 1);
			} else if ((int) take(b, bits_for(s->reference_sets)) >= s->reference_sets)
				return 0;
			if (s->long_references) {
				const int known = s->long_sets ? number(b, s->long_sets) : 0, count = known + number(b, 32);
				for (int i = 0; i < count; i++) {
					take(b, i < known ? bits_for(s->long_sets) : s->count_bits + 1);
					if (take(b, 1))
						number(b, ANY);
				}
			}
			if (s->motion)
				take(b, 1);
		}
		if (s->sao) {
			new.sao[0] = take(b, 1);
			new.sao[1] = s->chroma && take(b, 1);
		}
		new.qp = p->qp + signed_number(b, -128, 128);
		for (int i = 0; i < 2; i++)
			new.offsets[i] = p->offsets[i] + (p->slice_offsets ? signed_number(b, -12, 12) : 0);
		new.lists = p->offset_lists && take(b, 1);
		new.unfiltered = p->unfiltered;
		new.beta = p->beta;
		new.tc = p->tc;
		if (p->filter_override && take(b, 1)) {
			new.unfiltered = take(b, 1);
			if (!new.unfiltered) {
				new.beta = 2 * signed_number(b, -6, 6);
				new.tc = 2 * signed_number(b, -6, 6);
			}
		}
		new.across = p->across_slices;
		if (p->across_slices && (new.sao[0] || new.sao[1] || !new.unfiltered))
			new.across = take(b, 1);
	}
	new.parts = 0;
	if (p->tiles || p->sync) {
		new.parts = number(b, p->columns * (p->sync ? s->down : p->rows) - 1);
		if (new.parts) {
			new.size_bits = number(b, 31) + 1;
			new.sizes = *b;
			for (int i = 0; i < new.parts; i++)
				take(b, new.size_bits);
		}
	}
	if (p->slice_extension)
		skip(b, 8 * number(b, 1000));
	new.data = next_byte(b);
	if (b->wrong || new.qp > 51 || new.qp < -6 * (s->bits[0] - 8) || new.data > size)
		return 0;
	*slice = new;
	return 1;
}
