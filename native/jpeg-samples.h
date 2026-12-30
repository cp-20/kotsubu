/* Rows of samples for TIFF files, whose strips and tiles can be JPEG data. jpeg-reader.c
 * includes this. All of the data is there. It isn't a picture yet: the TIFF file says what
 * its samples mean, and a picture can need several of these readers at a time. So each one
 * takes little memory: it goes through all scans side by side, for some rows at a time. */

enum { SAMPLES_MEMORY = 1 << 20, MOST_SAMPLES_SCANS = 32 };

/* In promises: what the next row of MCUs changes */
#define SAMPLES_CHANGE(r) FIELDS(r, base, filled), TABLE_CHANGES, whole((r)->coefficients), whole((r)->samples); \
	IF_ANY((r)->kept); IF_ANY((r)->kept_input)

/* Proof: closed-tables; separate; no-tables */
int
jpeg_samples_tables(JpegReader *r, const uint8_t *file, size_t size)
{
	const Image tables = { .src = (uint8_t *) file, .len = size };
	jpeg_says_file();
	r->plain = 1;
	int status = 0;
	while (!status)
	LOOP(
		writes(status, r->pos, r->behind_scan, SEGMENT_CHANGES(r), FIELDS(r, w, component), TABLES_SAY)
		keeps(COMPONENTS(r) && r->pos <= size && (status > 0 || HEADER_STATE(r)))
		keeps(FILE_SAID(r) && FILE_WRONG(entered) && NOT_BEGUN(r))
		lessens(!status, size - r->pos)
	)
		status = read_segment(r, &tables only_proof(, &(size_t) { 0 }));
	/* The marker for the end can be missing. */
	if ((status != PICTURE_ENDS && status != FILE_ENDS) || r->components)
		return status > 0 ? status : 422;
	/* Nothing else counts for the data. */
	r->pos = 0;
	r->interval = r->jfif = r->adobe = 0;
	jpeg_says_shared(r);
	return 0;
}

/* Get memory for the first scan.
 * Proof: unwind start_samples.0:5 */
static int
start_samples(JpegReader *r)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && READER_EMPTY(r))
	writes(MADE_SIZES(r), FIELDS(r, space, behind), FIELDS(r, coefficients, plane), r->deep, r->memory, heap)
	gives(returned ? READER_OWNED(r) : SAMPLES_READY(r) && NOTHING_KEPT(r))
)
{
	if (r->w > MOST_SAMPLES || r->h > MOST_SAMPLES)
		return 413;
	if (!FACTORS(r))
		return 422;
	const int unit = r->lossless ? 1 : 8;
	r->out_w = r->w;
	r->out_h = r->h;
	r->across = divide_up(r->w, unit * r->most_h);
	r->down = divide_up(r->h, unit * r->most_v);
	r->lines = unit * r->most_v;
	r->exact = 1;
	/* The fast functions don't know pairs. */
	r->deep |= r->components == 2;
	const Image any = { .width = 1, .height = 1 };
	for (int i = 0; i < r->components; i++)
		choose_size(r, i, &any, unit, 0);
	if (r->memory > SAMPLES_MEMORY)
		r->memory = SAMPLES_MEMORY;
	if (choose_band(r) || (reads_bands(r) && r->most_kept > MOST_SAMPLES_SCANS) || allocate_rows(r))
		return 413;
	if (r->components > 2) {
		r->wide_stride = 2 * r->out_w + 2 * SLACK;
		r->wide = malloc(WIDE_BYTES(r));
		r->sums = malloc(r->wide_stride * sizeof(*r->sums));
		r->pixels = malloc(4 * r->out_w);
		if (!r->wide || !r->sums || !r->pixels)
			return 413;
	}
	if (r->band == r->down && !r->lossless)
		clear_last(r);
	/* This is always true. */
	return sizes_fit(r) && (r->components == 2 || columns_fit(r)) ? 0 : 422;
}

/* Get ready for the first scan, which has its header here. Proof: closed-tables */
static int
first_samples(JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && COMPONENTS(r) && object(r->scan, sizeof(Scan)) && object(r->codes, MOST_CODES * sizeof(Codes)) && READER_EMPTY(r)) needs(HEADER_STATE(r)) needs(FILE_SAID(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len))
	writes(FIELDS(r, component, filled), FIELDS(r, coefficients, kept_input), whole(r->codes), whole(r->scan), r->deep, r->memory, numbers.last, TABLES_SAY, heap ALSO(begun_says) ALSO(coded_say) ALSO(whole(known_say)))
	gives(returned ? READER_OWNED(r) : SAMPLES_READY(r) && r->pos <= img->len && HEADER_STATE(r))
	gives(FILE_SAID(r) && FILE_WRONG(before))
	gives(returned || PAST_SOS(r, img))
)
{
	const int n = segment_size(r, img);
	if (n < 1)
		return 422;
	const uint8_t *const p = img->src + r->pos + 4;
	int status = scan_kind(r, r->scan, p, n only_proof(, SOS_PAYLOAD(r, img)));
	if (status)
		return status;
	if (!r->h)
		return 415;
	Planned scan[MOST_SCANS];
	const int count = look_ahead(r, scan, img->src, r->pos, img->len only_proof(, &(size_t) { 0 }));
	r->buffered = 1;
	r->most_kept = count < MOST_SCANS ? count : MOST_SCANS;
	if (!r->progressive && !r->lossless)
		add_typical_codes(r->codes);
	if ((status = start_samples(r)) || (status = start_scan(r, p, n only_proof(, SOS_PAYLOAD(r, img)))))
		return status;
	if (r->progressive && count <= MOST_SCANS)
		plan_scans(r, scan, count);
	pass_header(r, n);
	return reads_bands(r) ? start_kept(r) : 0;
}

/* Read the scans. If their coefficients don't fit in memory, only find out where they are.
 * Proof: closed-tables; no-tables */
static int
read_samples(JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && READER_INPUT(r) && SAMPLES_READY(r)) needs(HEADER_STATE(r)) needs(FILE_SAID(r))
	needs(object(img, sizeof(*img)) && object(img->src, img->len) && r->pos <= img->len)
	writes(TABLE_CHANGES, numbers.last, TABLES_SAY, PART_CHANGES(r), whole(r->coefficients); IF_ANY(r->kept); IF_ANY(r->kept_codes); IF_ANY(r->kept_input))
	gives(FILE_SAID(r) && FILE_WRONG(before))
)
{
	int status = read_one_of_scans(r, img);
	while (!status)
	LOOP(
		writes(status, TABLE_CHANGES, numbers.last, TABLES_SAY, PART_CHANGES(r), whole(r->coefficients); IF_ANY(r->kept); IF_ANY(r->kept_codes); IF_ANY(r->kept_input))
		keeps((status || r->pos <= img->len) && COMPONENTS(r) && (status > 0 || HEADER_STATE(r)))
		keeps(FILE_SAID(r) && FILE_WRONG(entered))
		lessens(!status, img->len - r->pos)
	)
		if ((status = read_segment(r, img only_proof(, &(size_t) { 0 }))) == SCAN_STARTS && !(status = next_scan(r, img)))
			status = read_one_of_scans(r, img);
	return status == PICTURE_ENDS ? 0 : status > 0 ? status : 422;
}

/* Proof: closed-tables; separate; no-tables */
int
jpeg_samples_start(JpegReader *r, const uint8_t *file, size_t size, int ycc)
{
	const Image img = { .src = (uint8_t *) file, .len = size };
	jpeg_says_again(QUANT_NOW(r));
	jpeg_says_again_codes(r);
	r->plain = 1;
	int status = 0;
	while (!status)
	LOOP(
		writes(status, r->pos, r->behind_scan, SEGMENT_CHANGES(r), FIELDS(r, w, component), TABLES_SAY)
		keeps(COMPONENTS(r) && r->pos <= size && (status > 0 || HEADER_STATE(r)))
		keeps(FILE_SAID(r) && FILE_WRONG(entered))
		lessens(!status, size - r->pos)
	)
		status = read_segment(r, &img only_proof(, &(size_t) { 0 }));
	if (status != SCAN_STARTS)
		return status > 0 ? status : 422;
	if ((status = first_samples(r, &img)))
		return status;
	r->space = ycc ? YCC : RGB;
	return read_samples(r, &img);
}

/* Go on to the next row of MCUs. */
static int
more_samples(JpegReader *r, const Image *img)
PROMISE(
	needs(object(r, sizeof(*r)) && SAMPLES_READY(r) && object(img, sizeof(*img)) && object(img->src, img->len))
	writes(SAMPLES_CHANGE(r))
	gives(returned || (r->row >= 0 && r->row < r->down && r->rows == before(r->rows)))
)
{
	const int first = !r->filled;
	if (!first && r->row < r->down)
		r->row++;
	/* The sizes always fit. */
	if (r->row < 0 || r->row >= r->down || !sizes_fit(r) || r->base < 0 || r->band < 1 || r->base > r->row || r->keeping > (r->kept ? r->most_kept : 0))
		return 422;
	if (reads_bands(r) && (first || r->row - r->base >= r->band)) {
		r->base = r->row;
		const int stop = r->band < r->down - r->base ? r->base + r->band : r->down;
		if (stop == r->down && !r->lossless)
			clear_last(r);
		const int status = read_band(r, img, stop);
		if (status)
			return status;
	}
	for (int i = 0; i < r->components; i++)
	COUNTS(i, r->components, whole(r->samples))
		finish_samples(r, i);
	/* If colors are interpolated between rows, the last one has to wait. */
	const int stop = (r->row + 1) * r->lines - !!r->behind;
	r->filled = r->row + 1 < r->down && stop < r->out_h ? stop : r->out_h;
	return 0;
}

/* Colors as in the file of a TIFF picture. Their order in pixels is another one. */
static void
colors_row(const JpegReader *r, int y, uint8_t *out)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r)) needs(object(r->pixels, 4 * r->out_w))
	needs(r->components == 3 && y >= 0 && y < MOST_SAMPLES && r->row < r->down && object(out, 3 * r->out_w))
	writes(whole(out), whole(r->wide), whole(r->sums), whole(r->pixels))
)
{
	finish_pixels(r, y, r->pixels);
	const uint8_t *const in = r->pixels;
	for (int x = 0; x < r->out_w; x++)
	COUNTS(x, r->out_w, whole(out))
	{
		out[3 * x] = in[4 * x + 2];
		out[3 * x + 1] = in[4 * x + 1];
		out[3 * x + 2] = in[4 * x];
	}
}

/* One or four samples for each pixel, which mean anything
 * Proof: any-loads */
static void
plain_samples(const JpegReader *r, int y, uint8_t *out)
PROMISE(
	FOR_SIZES(r) FOR_COLUMNS(r)
	needs(READER_ROWS(r)) needs(READER_COLORS(r))
	needs((r->components == 1 || r->components == 4) && !r->deep && y >= 0 && y < MOST_SAMPLES && r->row < r->down)
	needs(object(out, r->components * r->out_w))
	writes(whole(out); r->components > 1: whole(r->wide); r->components > 1: whole(r->sums))
)
{
	const Component *const c = &r->component[0];
	const uint8_t *const first = sample_row(r, c, y - r->row * (c->v << c->scale) + 1);
	if (r->components == 1) {
		memcpy(out, first, r->out_w);
		return;
	}
	const uint8_t *const second = color_samples(r, 1, y), *const third = color_samples(r, 2, y), *const last = color_samples(r, 3, y);
	for (int x = 0; x < r->out_w; x++)
	COUNTS(x, r->out_w, whole(out))
	{
		out[4 * x] = first[x];
		out[4 * x + 1] = second[x];
		out[4 * x + 2] = third[x];
		out[4 * x + 3] = last[x];
	}
}

/* The same for any number of them, with 16 bits in memory */
static void
deep_samples(const JpegReader *r, int y, uint8_t *out)
PROMISE(
	FOR_SIZES(r)
	needs(READER_ROWS(r))
	needs(r->deep == 1 && y >= 0 && y < MOST_SAMPLES && r->row < r->down && object(out, r->components * r->out_w))
	writes(whole(out))
)
{
	const int n = r->components, most = largest_sample(r);
	DeepRow row;
	for (int i = 0; i < n; i++)
	COUNTS(i, n, row, whole(out))
	{
		find_deep_row(r, i, y, &row);
		for (int x = 0; x < r->out_w; x++)
		COUNTS(x, r->out_w, whole(out))
			out[n * x + i] = level_of(deep_sample(r, &row, x), most);
	}
}

int
jpeg_samples_row(JpegReader *r, const uint8_t *file, size_t size, uint8_t *out)
{
	const Image img = { .src = (uint8_t *) file, .len = size };
	if (r->rows < 0 || r->rows >= r->out_h || r->rows >= MOST_SAMPLES)
		return 422;
	if (r->rows >= r->filled) {
		const int status = more_samples(r, &img);
		if (status)
			return status;
	}
	/* The sizes always fit. */
	if (r->row < 0 || r->row >= r->down || !sizes_fit(r) || (r->components == 2 ? !r->deep : !columns_fit(r)))
		return 422;
	const int y = r->rows++;
	if (r->components == 3)
		colors_row(r, y, out);
	else if (r->deep)
		deep_samples(r, y, out);
	else
		plain_samples(r, y, out);
	return 0;
}
