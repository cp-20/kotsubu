/* Which of these rows differ from the row above them, for the pixels of a strip */
static uint32_t
new_rows(const Strips *s, const Strip *t, const uint8_t *rows, size_t stride, int count, int first, int w)
{
	const int n = between(1, 2 * t->pairs, w - t->first);
	uint32_t mask = 0;
	const uint8_t *const p = rows + 4 * t->first;
	if (first || !same_row(s->last + 4 * t->first, p - (s->last + 4 * t->first), n))
		mask = 1;
	if (stride)
		for (int i = 1; i < count; i++)
			mask |= (uint32_t) !same_row(p + (i - 1) * stride, stride, n) << i;
	return mask;
}

/* Make room for the groups of a batch. */
static void
strip_room(Strips *s, int i)
{
	Strip *const t = s->strip + i;
	if (t->groups + TOGETHER / 4 <= s->room)
		return;
	int16_t *const kept = s->kept + (size_t) i * s->room * s->size, *const begin = s->begin + i * (s->room + 1) * 4;
	const int n = t->groups - t->head;
	memmove(kept, kept + t->head * s->size, 2 * n * s->size);
	memmove(begin, begin + 4 * t->head, 2 * 4 * n);
	t->head = 0;
	t->groups = n;
}

/* Add the new rows of a batch to strips which are next to each other and have the same ones. */
static void
add_groups(Filter *f, const uint8_t *rows, size_t stride, uint32_t mask, int from, int end)
{
	Strips *const s = f->strips;
	const Strip *const a = s->strip + from, *const b = s->strip + end - 1;
	const int pairs = (b->first - a->first) / 2 + b->pairs;
	while (mask) {
		const uint8_t *row[4];
		int16_t begin[4] = { NEVER, NEVER, NEVER, NEVER };
		int n = 0;
		for (; n < 4 && mask; n++, mask &= mask - 1) {
			const int i = __builtin_ctz(mask);
			row[n] = rows + i * stride + 4 * a->first;
			begin[n] = f->lines + i;
		}
		for (int i = n; i < 4; i++)
			row[i] = row[n - 1];
		(f->alpha ? pack_clear : pack_opaque)(row, pairs, f->w - a->first, s->packed);
		for (int i = from; i < end; i++) {
			Strip *const t = s->strip + i;
			int16_t *const all = s->begin + i * (s->room + 1) * 4 + 4 * t->groups;
			memcpy(all, begin, 8);
			for (int k = 1; t->groups && k < 4 && all[-k] == NEVER; k++)
				all[-k] = begin[0];
			const int x = STRIP * i, columns = f->out_w - x < STRIP ? f->out_w - x : STRIP;
			(f->alpha ? group_clear : group_opaque)(s->packed + (f->alpha ? 16 : 8) * ((t->first - a->first) / 2), s->place + x, (const int16_t (*)[2]) s->weights + x * f->column_pairs,
				f->column_pairs, columns, s->kept + ((size_t) i * s->room + t->groups) * s->size);
			t->groups++;
		}
	}
}

/* Make the next new row. */
static void
strip_line(Filter *f)
{
	Strips *const s = f->strips;
	const int n = 2 * f->row_pairs, start = f->window.start;
	const Pair *const table = f->rows + f->done * f->row_pairs;
	int sum = 0;
	const int base = start, until = f->window.end;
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
		const int groups = t->groups - t->head;
		const int16_t *const kept = s->kept + ((size_t) i * s->room + t->head) * s->size;
		uint8_t *const line = f->line + 4 * STRIP * i;
		int same = before && those == groups;
		for (int k = 0; same && k < groups; k += 2)
			same = !wasm_v128_any_true(wasm_v128_xor(wasm_v128_load(b + 4 * k), wasm_v128_load(before + 4 * k)));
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
		int lane = 0;
		while (lane < 3 && b[lane + 1] <= base)
			lane++;
		if (f->alpha)
			strip_clear(kept, weights, groups, line);
		else if (lane + 1 == 4 * groups || b[lane + 1] >= until)
			strip_flat(kept, lane, line);
		else
			strip_opaque(kept, weights, groups, line);
	}
}

static void
strip_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	Strips *const s = f->strips;
	for (int i = 0; i < count;) {
		const int n = between(1, count - i, TOGETHER);
		const uint8_t *const batch = rows + i * stride;
		uint32_t mask = 0;
		int from = 0;
		for (int k = 0; k < s->count; k++) {
			const uint32_t those = new_rows(s, s->strip + k, batch, stride, n, !f->lines, f->w);
			if (those)
				strip_room(s, k);
			if (k > from && (those != mask || (s->strip[k].first - s->strip[from].first) / 2 + s->strip[k].pairs > CHANNEL / 8 - 2)) {
				add_groups(f, batch, stride, mask, from, k);
				from = k;
			}
			mask = those;
		}
		add_groups(f, batch, stride, mask, from, s->count);
		memcpy(s->last, batch + (n - 1) * stride, 4 * f->w);
		i += n;
		f->fed += n;
		f->lines += n;
		while (f->window.end <= f->lines) {
			strip_line(f);
			place_row(f, f->line, out);
			f->window = next_window(&f->down, f->done, f->row_pairs, 0);
		}
	}
}
