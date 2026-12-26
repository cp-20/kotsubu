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

/* Blocks from `from` to `end`, both even */
static void
add_block_range(const Filter *f, const uint8_t *row, size_t step, int16_t *sums, int from, int end)
{
	const int n = f->block.w, bits = f->block.bits, blocks = f->blocks, out = block_out(f->w, n, blocks), first = out ? 2 : 0;
	int last = blocks - (out > 0) & ~1;
	if (f->w - (n * last - out) < BEHIND(n))
		last -= 2;
	last = between(first, last, blocks);
	if (first && from == 0)
		add_few_blocks(f, row, step, sums, 0, 1);
	const int a = from > first ? from : first, b = end < last ? end : last;
	if (a < b)
		add_pairs_of_blocks(row + 4 * (n * a - out), step, sums + 4 * a, n, (b - a) / 2, f->alpha, bits);
	if (last < blocks && end > last)
		add_few_blocks(f, row, step, sums, last, between(1, (blocks + 1 - last) / 2, 2));
}

/* Add up the blocks of a line from `from` to `end`. */
static void
sum_line(const Filter *f, const Source *source, int line, int from, int end)
{
	const Strips *const s = f->strips;
	const int stop = between(0, end, f->blocks + 1 & ~1);
	int16_t *const sums = s->wide + BLOCK_ROW(f) / 2 * line;
	const int top = LINE_START(f, f->lines + line), bottom = LINE_START(f, f->lines + line + 1);
	for (int x = 4 * from; x < 4 * stop; x += 8)
		wasm_v128_store(sums + x, wasm_i16x8_splat(f->alpha ? -32768 : 0));
	for (int y = top; y < bottom; y++) {
		const size_t step = y + 1 < bottom && !f->alpha ? source->row[y + 1] - source->row[y] : 0;
		const int both = step && step <= 1 << 16;
		add_block_range(f, source->row[y], both ? step : 0, sums, from, stop);
		y += both;
	}
	if (bottom - top < f->block.h) {
		const int start = f->alpha ? 32768 : 0, there = bottom - top;
		for (int x = 4 * from; x < 4 * stop; x++)
			sums[x] = (2 * f->block.h * (sums[x] + start) + there) / (2 * there) - start;
	}
}

/* All blocks that the strips need, each of them once */
static void
sum_lines(const Filter *f, const Source *source, const uint32_t *masks, int lines)
{
	const Strips *const s = f->strips;
	for (int line = 0; line < lines; line++) {
		int from = 0, end = 0;
		for (int i = 0; i < s->count; i++) {
			if (!(masks[i] >> line & 1))
				continue;
			const Strip *const t = s->strip + i;
			if (t->first > end) {
				if (from < end)
					sum_line(f, source, line, from, end);
				from = t->first;
			}
			end = t->first + 2 * t->pairs;
		}
		if (from < end)
			sum_line(f, source, line, from, end);
	}
}

/* So many groups for these lines */
#define GROUPS(mask) ((__builtin_popcount(mask) + 3) / 4)

/* Add the new lines of a batch to strips which are next to each other and have the same ones. */
static void
add_groups(Filter *f, const Source *source, uint32_t mask, int from, int end)
{
	Strips *const s = f->strips;
	const Strip *const a = s->strip + from, *const b = s->strip + end - 1;
	const int pairs = (b->first - a->first) / 2 + b->pairs;
	const uint32_t size = BLOCK_ROW(f);
	while (mask) {
		int lines[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int n = 0, alpha = 0, kind = f->alpha ? CLEAR : f->block.w > 1 ? WIDE : BYTES;
		for (; n < 4 && mask; n++, mask &= mask - 1) {
			lines[n] = __builtin_ctz(mask);
			begin[n] = f->lines + lines[n];
		}
		if (f->block.w == 1) {
			const uint8_t *row[4];
			for (int i = 0; i < 4; i++)
				row[i] = source->row[lines[i < n ? i : n - 1]] + 4 * a->first;
			if (!f->alpha)
				pack_opaque(row, pairs, f->w - a->first, s->packed);
			else if (s->wary <= 0 && pack_looking(row, pairs, f->w - a->first, s->packed))
				kind = OPAQUE_BYTES;
			else {
				if (s->wary > 0)
					s->wary--;
				else
					s->wary = s->patience *= s->patience < 256 ? 2 : 1;
				pack_clear(row, pairs, f->w - a->first, s->packed);
			}
		}
		else {
			const int16_t *row[4];
			for (int i = 0; i < 4; i++)
				row[i] = s->wide + size / 2 * lines[i < n ? i : n - 1] + 4 * a->first;
			alpha = row[0][7];
			if (pack_wide(row, pairs, s->packed, f->alpha))
				kind = SAME_ALPHA;
		}
		const int each = kind == BYTES || kind == OPAQUE_BYTES ? 24 : kind == WIDE ? 48 : 64;
		for (int i = from; i < end; i++) {
			Strip *const t = s->strip + i;
			int16_t *const all = s->begin + i * (s->room + 1) * 4 + 4 * t->groups;
			memcpy(all, begin, 8);
			for (int k = 1; t->groups && k < 4 && all[-k] == NEVER; k++)
				all[-k] = begin[0];
			const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
			const uint8_t *const packed = s->packed + each * ((t->first - a->first) / 2);
			const int16_t (*const weights)[2] = (const int16_t (*)[2]) s->weights + x * f->column_pairs;
			int16_t *const values = s->values + ((size_t) i * s->room + t->groups) * s->size;
			if (kind == OPAQUE_BYTES)
				group_looked(packed, s->place + x, weights, f->column_pairs, columns, values, f->block.one);
			else if (kind == SAME_ALPHA)
				group_same(packed, s->place + x, weights, f->column_pairs, columns, values, f->block.one, alpha);
			else if (f->alpha)
				group_clear(packed, s->place + x, weights, f->column_pairs, columns, values, f->block.one);
			else if (f->block.w > 1)
				group_wide(packed, s->place + x, weights, f->column_pairs, columns, values);
			else
				group_opaque(packed, s->place + x, weights, f->column_pairs, columns, values);
			t->groups++;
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

static void
strip_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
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
		while (lines < (f->block.w > 1 ? MOST_WIDE : MOST_LINES) && f->lines + lines < f->down.from && LINE_START(f, f->lines + lines + 1) <= all)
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
			if (f->block.w > 1)
				sum_lines(f, &source, masks, lines);
			for (int from = 0, k; from < s->count; from = k) {
				uint32_t mask = masks[from];
				/* Neighbours can take a line that isn't new for them if it costs no other group. */
				for (k = from + 1; k < s->count; k++) {
					const uint32_t both = mask | masks[k];
					if (masks[k] != mask && (f->block.w > 1 || __builtin_popcount(mask) < 3 || __builtin_popcount(masks[k]) < 3 || GROUPS(both) > GROUPS(mask) || GROUPS(both) > GROUPS(masks[k])))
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
