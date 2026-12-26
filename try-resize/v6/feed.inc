/* Make room for the groups of a batch. */
static void
strip_room(Strips *s, int i)
{
	Strip *const t = s->strip + i;
	if (t->groups + MOST_LINES / 4 <= s->room)
		return;
	int16_t *const values = s->values + (size_t) i * s->room * s->size, *const begin = s->begin + i * (s->room + 1) * 4;
	const int n = t->groups - t->head;
	if (n + MOST_LINES / 4 > s->room)
		__builtin_trap();
	memmove(values, values + t->head * s->size, 2 * n * s->size);
	memmove(begin, begin + 4 * t->head, 2 * 4 * n);
	t->head = 0;
	t->groups = n;
}

/* The next source rows */
typedef struct {
	const uint8_t *row[MOST_ROWS];
	int n;                     /* so many are there */
} Source;

/* The first row of a line, from the first source row of this batch on */
#define LINE_START(f, line) (block_start((f)->h, (f)->block.h, (f)->down.from, line) - ((f)->fed - (f)->strips->held))

/* So many groups for these lines */
#define GROUPS(mask) ((__builtin_popcount(mask) + 3) / 4)

/* Get the place for the next group of a strip, whose rows count from these lines on. */
static int16_t *
next_group(Strips *s, int i, const int16_t begin[4])
{
	Strip *const t = s->strip + i;
	int16_t *const all = s->begin + i * (s->room + 1) * 4 + 4 * t->groups;
	memcpy(all, begin, 8);
	for (int k = 1; t->groups && k < 4 && all[-k] == NEVER; k++)
		all[-k] = begin[0];
	return s->values + ((size_t) i * s->room + t->groups++) * s->size;
}

/* Reduce the columns of a strip in four rows with 16 bits. */
static void
wide_strip(const Filter *f, int i, const int16_t *const row[4], int16_t *values)
{
	const Strips *const s = f->strips;
	const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
	(f->alpha ? group_clear : group_wide)(row, s->place + x, (const int16_t (*)[2]) s->weights + x * f->column_pairs, f->column_pairs, columns, values, f->block.one);
}

/* Add the new lines of a batch to strips which are next to each other and have the same ones. */
static void
add_groups(Filter *f, const Source *source, uint32_t mask, int from, int end)
{
	Strips *const s = f->strips;
	const Strip *const a = s->strip + from, *const b = s->strip + end - 1;
	const int pairs = (b->first - a->first) / 2 + b->pairs;
	while (mask) {
		int lines[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int n = 0;
		for (; n < 4 && mask; n++, mask &= mask - 1) {
			lines[n] = __builtin_ctz(mask);
			begin[n] = f->lines + lines[n];
		}
		const uint8_t *row[4];
		for (int i = 0; i < 4; i++)
			row[i] = source->row[lines[i < n ? i : n - 1]] + 4 * a->first;
		if (!f->alpha)
			pack_opaque(row, pairs, f->w - a->first, s->packed);
		else if (s->wary > 0 || !pack_looking(row, pairs, f->w - a->first, s->packed)) {
			if (s->wary > 0)
				s->wary--;
			else
				s->wary = s->patience *= s->patience < 256 ? 2 : 1;
			const int16_t *wide[4];
			for (int i = 0; i < 4; i++) {
				int16_t *const to = s->wide + 4 * PADDED(f->w) * (i < n ? i : n - 1);
				if (i < n)
					widen(row[i], to, between(1, 2 * pairs, f->w - a->first), 1);
				wide[i] = to;
			}
			for (int i = from; i < end; i++) {
				const int16_t *part[4];
				for (int k = 0; k < 4; k++)
					part[k] = wide[k] + 4 * (s->strip[i].first - a->first);
				wide_strip(f, i, part, next_group(s, i, begin));
			}
			continue;
		}
		for (int i = from; i < end; i++) {
			const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
			const uint8_t *const packed = s->packed + 24 * ((s->strip[i].first - a->first) / 2);
			const int16_t (*const weights)[2] = (const int16_t (*)[2]) s->weights + x * f->column_pairs;
			int16_t *const values = next_group(s, i, begin);
			if (f->alpha)
				group_looked(packed, s->place + x, weights, f->column_pairs, columns, values, f->block.one);
			else
				group_opaque(packed, s->place + x, weights, f->column_pairs, columns, values);
		}
	}
}

/* Make the next new row. */
STEP void
strip_line(Filter *f)
{
	Strips *const s = f->strips;
	const int n = 2 * f->row_pairs, base = f->window.start, until = f->window.end;
	const Pair *const table = f->rows + f->done * f->row_pairs;
	int sum = 0;
	for (int k = 0; k < f->row_pairs; k++) {
		s->sums[2 * k] = sum;
		sum += table[k].weight[0];
		s->sums[2 * k + 1] = sum;
		sum += table[k].weight[1];
	}
	s->sums[n] = sum;
	int16_t weights[8 * 64];
	const int16_t *before = NULL;
	int those = 0;
	for (int i = 0; i < s->count; i++) {
		Strip *const t = s->strip + i;
		const int16_t *const begins = s->begin + i * (s->room + 1) * 4;
		while (t->head + 1 < t->groups && begins[4 * t->head + 4] <= base)
			t->head++;
		const int16_t *const b = begins + 4 * t->head;
		/* Lines of a batch can be behind the window. */
		int groups = t->groups - t->head;
		while (groups > 1 && b[4 * groups - 4] >= until)
			groups--;
		const int16_t *const values = s->values + ((size_t) i * s->room + t->head) * s->size;
		uint8_t *const line = f->line + 4 * STRIP * i;
		int lane = 0;
		while (lane < 3 && b[lane + 1] <= base)
			lane++;
		if (lane + 1 == 4 * groups || b[lane + 1] >= until) {
			if (f->alpha)
				strip_flat_clear(values, lane, line);
			else
				strip_flat(values, lane, line);
			continue;
		}
		int same = before && those == groups;
		for (int k = 0; same && k < groups; k++)
			same = !memcmp(b + 4 * k, before + 4 * k, 8);
		if (!same) {
			int last = 0;
			for (int k = 0; k < 4 * groups; k++) {
				const int next = k + 1 < 4 * groups ? between(0, b[k + 1] - base, n) : n;
				const int v = s->sums[next] - s->sums[last];
				weights[2 * (k & ~3) + (k & 3)] = weights[2 * (k & ~3) + 4 + (k & 3)] = v;
				last = next;
			}
			before = b;
			those = groups;
		}
		if (f->alpha)
			strip_clear(values, weights, groups, line);
		else
			strip_opaque(values, weights, groups, line);
	}
}

/* Which of these lines differ from the one above, for the pixels of a strip */
STEP uint32_t
new_lines(const Filter *f, const Strip *t, int count, int rows)
{
	const Strips *const s = f->strips;
	const int h = f->block.h;
	uint64_t differ = 0;
	for (int i = t->from; i < t->end; i++)
		differ |= s->differ[i];
	/* The last of these rows has the highest bit. */
	uint32_t mask = 0;
	if (h == 1)
		mask = differ >> (64 - rows);
	else
		for (int i = 0; i < count; i++) {
			const int line = f->lines + i, start = LINE_START(f, line), end = LINE_START(f, line + 1), whole = LINE_START(f, line - (line > 0));
			const int same = line && end - start == h && start - whole == h && !(differ << (rows - end) >> (64 - (2 * h - 1)));
			mask |= (uint32_t) !same << i;
		}
	return f->lines ? mask : mask | 1;
}

/* Are n pixels the same? Rows often differ where the last ones did, so this looks there first. */
static int
same_again(const uint8_t *above, const uint8_t *row, int n, int *where)
{
	if (n < 16)
		return !memcmp(above, row, 4 * n);
	const size_t step = row - above;
	if (!same_sixteen(row + 4 * *where, above + 4 * *where, step))
		return 0;
	for (int x = 0; x < n; x += 16) {
		const int at = x + 16 < n ? x : n - 16;
		if (!same_sixteen(row + 4 * at, above + 4 * at, step)) {
			*where = at;
			return 0;
		}
	}
	return 1;
}

/* Turn the pending lines of blocks into a group for each strip that has a new one. */
static void
take_lines(Filter *f)
{
	Strips *const s = f->strips;
	const int n = s->pending, first = !s->number[0];
	for (int i = 0; i < s->count; i++) {
		const Strip *const t = s->strip + i;
		const int width = between(1, 2 * t->pairs, (f->blocks + 1 & ~1) - t->first);
		const int16_t *row[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int count = 0;
		for (int k = 1; k <= n; k++) {
			const uint8_t *const above = (const uint8_t *) (s->slot[k - 1] + 4 * t->first), *const now = (const uint8_t *) (s->slot[k] + 4 * t->first);
			if ((k > 1 || !first) && same_again(above, now, 2 * width, &s->strip[i].where))
				continue;
			row[count] = (const int16_t *) now;
			begin[count++] = s->number[k];
		}
		if (!count)
			continue;
		for (int k = count; k < 4; k++)
			row[k] = row[count - 1];
		strip_room(s, i);
		wide_strip(f, i, row, next_group(s, i, begin));
	}
	int16_t *const last = s->slot[0];
	s->slot[0] = s->slot[n];
	s->slot[n] = last;
	if (n < 4) { /* A line that isn't complete is behind them. */
		int16_t *const next = s->slot[1];
		s->slot[1] = s->slot[n + 1];
		s->slot[n + 1] = next;
	}
	else {
		int16_t *const next = s->slot[1];
		s->slot[1] = s->slot[5];
		s->slot[5] = next;
	}
	s->number[0] = 1;
	s->pending = 0;
}

/* The same for blocks. Lines are complete rows of them. */
static void
block_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	Strips *const s = f->strips;
	const int bh = f->block.h;
	const size_t size = 4 * f->w;
	if (!f->fed)
		s->number[0] = 0;
	for (int used = 0; used < count;) {
		const int n = between(1, count - used, MOST_ROWS);
		const uint8_t *const batch = rows + used * stride;
		int16_t equal[MOST_ROWS];
		for (int i = 0; i < n; i++) {
			const uint8_t *const row = batch + i * stride, *const above = i ? row - stride : s->hold;
			s->equal = (i || f->fed) && (row == above || same_again(above, row, f->w, &s->where)) ? between(0, s->equal + 1, 1000) : 0;
			equal[i] = s->equal;
		}
		memcpy(s->hold, batch + (n - 1) * stride, size);
		for (int i = 0; i < n;) {
			const int line = s->seen, top = block_start(f->h, bh, f->down.from, line), height = block_start(f->h, bh, f->down.from, line + 1) - top;
			const int left = height - f->added, more = left < n - i ? left : n - i;
			if (!f->added && more == bh && equal[i + bh - 1] >= 2 * bh - 1 && line > 0 && top - block_start(f->h, bh, f->down.from, line - 1) == bh) {
				s->seen++;
				i += bh;
				continue;
			}
			int16_t *const sums = s->slot[1 + s->pending];
			if (!f->added)
				for (uint32_t x = 0; x < BLOCK_ROW(f) / 2; x += 8)
					wasm_v128_store(sums + x, wasm_i16x8_splat(f->alpha ? -32768 : 0));
			for (int k = 0; k < more; k++) {
				const int both = k + 1 < more && stride && !f->alpha;
				add_to_blocks(f, batch + (i + k) * stride, both ? stride : 0, sums);
				k += both;
			}
			i += more;
			f->added += more;
			if (f->added < height)
				break;
			f->added = 0;
			if (height < bh)
				fill_blocks(f, sums, height);
			s->number[1 + s->pending++] = line;
			s->seen++;
			if (s->pending == 4)
				take_lines(f);
		}
		used += n;
		f->fed += n;
		if (s->pending && f->fed == f->h)
			take_lines(f);
		f->lines = s->pending ? s->number[1] : s->seen;
		while (f->window.end <= f->lines) {
			strip_line(f);
			place_row(f, f->line, out);
			f->window = next_window(&f->down, f->done, f->row_pairs, 0);
		}
	}
}

static void
strip_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	if (f->block.w > 1) {
		block_rows(f, rows, stride, count, out);
		return;
	}
	Strips *const s = f->strips;
	const size_t size = 4 * f->w;
	/* The last rows can be more than one batch. */
	for (int used = 0; used < count || (f->fed == f->h && f->lines < f->down.from);) {
		Source source;
		const int held = s->held, more = between(0, count - used, MOST_ROWS - held), all = held + more;
		const uint8_t *const next = rows + used * stride;
		for (int i = 0; i < held; i++)
			source.row[i] = s->hold + (1 + i) * size;
		for (int i = 0; i < more; i++)
			source.row[held + i] = next + i * stride;
		used += more;
		f->fed += more;
		s->held = all;             /* for LINE_START */
		int lines = 0;
		while (lines < MOST_LINES && f->lines + lines < f->down.from && LINE_START(f, f->lines + lines + 1) <= all)
			lines++;
		const int last = f->fed == f->h;
		if (lines >= 4 && !(last && f->lines + lines == f->down.from))
			lines &= ~3;
		else if (!last && all < HOLD)
			lines = 0;
		const int n = lines ? LINE_START(f, f->lines + lines) : 0;
		if (n) {
			const uint8_t *const above = f->lines ? s->hold : source.row[0];
			const int old = held < n ? held : n;
			if (old)
				compare_rows(above, s->hold + size, size, old, f->w, s->differ);
			if (n > old)
				compare_rows(old ? source.row[old - 1] : above, next, stride, n - old, f->w, s->differ);
			uint32_t masks[MOST_SAMPLES / STRIP];
			for (int k = 0; k < s->count; k++)
				if ((masks[k] = new_lines(f, s->strip + k, lines, n)))
					strip_room(s, k);
			for (int from = 0, k; from < s->count; from = k) {
				uint32_t mask = masks[from];
				/* Neighbours can take a line that isn't new for them if it costs no other group. */
				for (k = from + 1; k < s->count; k++) {
					const uint32_t both = mask | masks[k];
					if (masks[k] != mask && (__builtin_popcount(mask) < 3 || __builtin_popcount(masks[k]) < 3 || GROUPS(both) > GROUPS(mask) || GROUPS(both) > GROUPS(masks[k])))
						break;
					mask = both;
				}
				add_groups(f, &source, mask, from, k);
			}
			f->lines += lines;
			memmove(s->hold, source.row[n - 1], size);
			while (f->window.end <= f->lines) {
				strip_line(f);
				place_row(f, f->line, out);
				f->window = next_window(&f->down, f->done, f->row_pairs, 0);
			}
		}
		for (int i = n; i < all; i++)
			memmove(s->hold + (1 + i - n) * size, source.row[i], size);
		s->held = all - n;
	}
}
