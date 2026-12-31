/* jpeg-repack.c against libjpeg-turbo: both files have to give the same pixels and mean the same */
#include "check.h"
#include "../jpeg-repack.h"
#include "../codec.h"
#include <jpeglib.h>
#include <setjmp.h>

/* ---- What the reader needs from other files ---- */

void
resize_rows(Filter *f, const uint8_t *rows, size_t stride, int count, uint8_t *out)
{
	(void) f, (void) rows, (void) stride, (void) count, (void) out;
}

void
resize_free(Filter *f)
{
	(void) f;
}

int
save_profile(Image *img, const uint8_t *profile, size_t size)
{
	(void) img, (void) profile, (void) size;
	return 0;
}

int
dimensions_limit(Image *img, int w, int h, int pixels)
{
	(void) img, (void) w, (void) h, (void) pixels;
	return 413;
}

int
prepare(Image *img, int w, int h, int orientation, int alpha)
{
	(void) img, (void) w, (void) h, (void) orientation, (void) alpha;
	return 413;
}

int
prepare_planes(Image *img, int orientation)
{
	(void) img, (void) orientation;
	return 413;
}

/* ---- libjpeg ---- */

typedef struct {
	struct jpeg_error_mgr manager;
	jmp_buf stop;
} Errors;

static void
give_up(j_common_ptr c)
{
	longjmp(((Errors *) c->err)->stop, 1);
}

/* The last one */
static char complaint[JMSG_LENGTH_MAX];

static void
count_warning(j_common_ptr c, int level)
{
	if (level < 0) {
		c->err->format_message(c, complaint);
		c->err->num_warnings++;
	}
}

static struct jpeg_error_mgr *
start_errors(Errors *e)
{
	jpeg_std_error(&e->manager);
	e->manager.error_exit = give_up;
	e->manager.emit_message = count_warning;
	return &e->manager;
}

typedef struct {
	int fine, complaints;
	int w, h, channels, progressive;
	int several;                   /* scans */
	J_COLOR_SPACE space;
	char complaint[JMSG_LENGTH_MAX];
	uint8_t *pixels;
	uint32_t profile;              /* the sum of its bytes */
	int orientation;
} Picture;

static Picture
decode(const uint8_t *file, size_t size)
{
	static Picture p;
	memset(&p, 0, sizeof(p));
	Errors e;
	struct jpeg_decompress_struct c;
	c.err = start_errors(&e);
	if (setjmp(e.stop)) {
		jpeg_destroy_decompress(&c);
		return p;
	}
	jpeg_create_decompress(&c);
	jpeg_mem_src(&c, file, size);
	jpeg_save_markers(&c, JPEG_APP0 + 1, 0xffff);
	jpeg_save_markers(&c, JPEG_APP0 + 2, 0xffff);
	jpeg_read_header(&c, TRUE);
	p.w = c.image_width;
	p.h = c.image_height;
	p.space = c.jpeg_color_space;
	p.orientation = 1;
	for (jpeg_saved_marker_ptr m = c.marker_list; m; m = m->next)
		if (m->marker == JPEG_APP0 + 1 && m->data_length >= 30 && !memcmp(m->data, "Exif", 4)) {
			p.orientation = m->data[25];
			break;
		}
	JOCTET *profile;
	unsigned length;
	if (jpeg_read_icc_profile(&c, &profile, &length)) {
		p.profile = 1;
		for (unsigned i = 0; i < length; i++)
			p.profile = 31 * p.profile + profile[i];
		free(profile);
	}
	const int several = jpeg_has_multiple_scans(&c);
	jpeg_start_decompress(&c);
	p.channels = c.output_components;
	const size_t row = (size_t) p.w * p.channels;
	p.pixels = malloc(row * p.h);
	while (c.output_scanline < c.output_height)
		jpeg_read_scanlines(&c, &(JSAMPROW) { p.pixels + row * c.output_scanline }, 1);
	p.progressive = c.progressive_mode;
	p.several = several;
	jpeg_finish_decompress(&c);
	p.complaints = e.manager.num_warnings;
	strcpy(p.complaint, p.complaints ? complaint : "");
	p.fine = 1;
	jpeg_destroy_decompress(&c);
	return p;
}

/* ---- Random files ---- */

static void
random_pixels(uint8_t *out, int w, int h, int n)
{
	const int kind = some(6), step = 1 + some(40);
	uint8_t base[4];
	for (int i = 0; i < 4; i++)
		base[i] = some(256);
	for (int y = 0; y < h; y++)
		for (int x = 0; x < w; x++)
			for (int i = 0; i < n; i++, out++)
				*out = kind == 0 ? some(256) : kind == 1 ? base[i] : kind == 2 ? base[i] + x * step / 8 + y : kind == 3 ? (x / step + y / step) % 2 * 255 :
					kind == 4 ? smaller(255, base[i] / 2 + some(step)) : x * 255 / w * (1 + i) + (some(20) ? 0 : some(200));
}

/* Any order of scans that T.81 allows */
static int
random_scans(jpeg_scan_info *scan, int components)
{
	int n = 0, low[4], top = some(3);
	if (some(2)) {
		scan[n++] = (jpeg_scan_info) { .comps_in_scan = components, .component_index = { 0, 1, 2, 3 }, .Al = top };
	} else
		for (int i = 0; i < components; i++)
			scan[n++] = (jpeg_scan_info) { .comps_in_scan = 1, .component_index = { i }, .Al = top };
	for (int i = 0; i < components; i++) {
		low[i] = some(4);
		for (int from = 1; from < 64;) {
			const int to = some(2) ? 63 : from + some(64 - from);
			scan[n++] = (jpeg_scan_info) { .comps_in_scan = 1, .component_index = { i }, .Ss = from, .Se = to, .Al = low[i] };
			from = to + 1;
		}
	}
	for (int l = 3; l-- > 0;)
		for (int i = 0; i < components; i++)
			if (l < low[i]) {
				const int cut = some(2) ? 63 : 1 + some(63);
				scan[n++] = (jpeg_scan_info) { .comps_in_scan = 1, .component_index = { i }, .Ss = 1, .Se = cut, .Ah = l + 1, .Al = l };
				if (cut < 63)
					scan[n++] = (jpeg_scan_info) { .comps_in_scan = 1, .component_index = { i }, .Ss = cut + 1, .Se = 63, .Ah = l + 1, .Al = l };
			}
	while (top-- > 0)
		scan[n++] = (jpeg_scan_info) { .comps_in_scan = components, .component_index = { 0, 1, 2, 3 }, .Ah = top + 1, .Al = top };
	return n;
}

/* An RGB profile with any contents */
static void
write_random_profile(struct jpeg_compress_struct *c)
{
	const int n = some(8) ? 132 + some(3000) : 70000;
	uint8_t *const p = malloc(n);
	for (int i = 0; i < n; i++)
		p[i] = some(256);
	jpeg_write_icc_profile(c, p, n);
	free(p);
}

static size_t
random_file(uint8_t **file)
{
	static const uint8_t COLORS[] = { 1, 3, 3, 3, 3, 4 };
	const int components = COLORS[some(6)], large = !some(12), w = 1 + some(large ? 900 : 90), h = 1 + some(large ? 900 : 90);
	uint8_t *const pixels = malloc((size_t) w * h * components);
	random_pixels(pixels, w, h, components);
	Errors e;
	struct jpeg_compress_struct c;
	c.err = start_errors(&e);
	unsigned long size = 0;
	*file = NULL;
	if (setjmp(e.stop)) {
		/* The buffer of libjpeg, which *file only tells at the end */
		if (c.dest)
			c.dest->term_destination(&c);
		jpeg_destroy_compress(&c);
		free(pixels);
		return 0;
	}
	jpeg_create_compress(&c);
	jpeg_mem_dest(&c, file, &size);
	c.image_width = w;
	c.image_height = h;
	c.input_components = components;
	c.in_color_space = components == 1 ? JCS_GRAYSCALE : components == 3 ? JCS_RGB : JCS_CMYK;
	jpeg_set_defaults(&c);
	jpeg_set_quality(&c, some(4) ? 50 + some(51) : 1 + some(100), some(2));
	if (components == 3 && !some(6))
		jpeg_set_colorspace(&c, JCS_RGB);
	if (components == 4 && some(2))
		jpeg_set_colorspace(&c, JCS_YCCK);
	c.write_JFIF_header &= !!some(3);
	for (int i = 0; i < components && some(3); i++) {
		c.comp_info[i].h_samp_factor = 1 + some(2);
		c.comp_info[i].v_samp_factor = 1 + some(2);
	}
	c.optimize_coding = some(2);
	c.restart_interval = some(4) ? 0 : 1 + some(30);
	jpeg_scan_info scans[100];
	if (some(3) == 0) {
		c.num_scans = random_scans(scans, components);
		c.scan_info = scans;
	} else if (components > 1 && !some(4)) {
		/* A scan for each component, without bits that come later */
		for (int i = 0; i < components; i++)
			scans[i] = (jpeg_scan_info) { .comps_in_scan = 1, .component_index = { i }, .Se = 63 };
		c.num_scans = components;
		c.scan_info = scans;
	}
	jpeg_start_compress(&c, TRUE);
	if (some(2)) {
		const uint8_t exif[32] = { 'E', 'x', 'i', 'f', 0, 0, 'M', 'M', 0, 42, 0, 0, 0, 8, 0, 1, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, 1 + some(8) };
		jpeg_write_marker(&c, JPEG_APP0 + 1, exif, sizeof(exif));
	}
	if (!some(4))
		write_random_profile(&c);
	if (!some(4))
		jpeg_write_marker(&c, JPEG_COM, pixels, smaller(w, 1000));
	while (c.next_scanline < c.image_height)
		jpeg_write_scanlines(&c, &(JSAMPROW) { pixels + (size_t) w * components * c.next_scanline }, 1);
	jpeg_finish_compress(&c);
	jpeg_destroy_compress(&c);
	free(pixels);
	return size;
}

/* ---- Comparisons ---- */

static long files, smaller_files, damaged_files, damaged_repacked, sequential;
static double before, after;

static char changes[200];
static uint8_t *
join(const Output *out)
{
	uint8_t *const file = malloc(out->size + 1);
	size_t at = 0;
	for (const Piece *p = out->first; p; p = p->next) {
		memcpy(file + at, p->data, p->size);
		at += p->size;
	}
	return file;
}

static int
difference(const Picture *a, const Picture *b)
{
	int i = 0;
	while (a->pixels[i] == b->pixels[i])
		i++;
	return i;
}

/* Returns whether it is progressive. */
static int
check_result(const uint8_t *file, size_t size, const Picture *want, int round, int damaged)
{
	const Picture got = decode(file, size);
	if (!got.fine || got.complaints > want->complaints)
		fail("round %d: libjpeg can't read the result (%s, %d complaints: %s)%s", round, got.fine ? "damaged" : "refused", got.complaints, got.complaint, damaged ? changes : "");
	else if (got.w != want->w || got.h != want->h || got.channels != want->channels || got.space != want->space)
		fail("round %d: %d x %d with %d channels in space %d became %d x %d, %d, %d", round, want->w, want->h, want->channels, want->space, got.w, got.h, got.channels, got.space);
	/* With several scans, damaged data can give anything. */
	else if (!(damaged && want->several) && memcmp(got.pixels, want->pixels, (size_t) got.w * got.h * got.channels))
		fail("round %d: other pixels (%s file, %d complaints %s, %d x %d, %d channels, first at %d of %d; %d %d)%s", round, damaged ? "damaged" : "valid", want->complaints, want->complaint, want->w, want->h, want->channels, difference(&got, want), want->w * want->h * want->channels, got.pixels[difference(&got, want)], want->pixels[difference(&got, want)], damaged ? changes : "");
	/* The test only looks at one byte of it. */
	if (!damaged && got.orientation != want->orientation)
		fail("round %d: orientation %d instead of %d", round, got.orientation, want->orientation);
	if (got.profile != want->profile)
		fail("round %d: another profile", round);
	free(got.pixels);
	return got.progressive;
}

static int
try_file(const uint8_t *file, size_t size, int round, int damaged)
{
	const int ways = (some(2) ? EFFORT_SMALL : EFFORT_BALANCED) << 4 | (some(2) ? NO_LIMIT : 0) << 11;
	Output out = { 0 };
	RepackedSize found = { 0 };
	/* A copy, so that the sanitizer sees reads behind its end */
	uint8_t *const copy = malloc(size);
	memcpy(copy, file, size);
	const int status = jpeg_repack(copy, size, ways, &out, &found);
	free(copy);
	if (!status) {
		int progressive = 0;
		const Picture want = decode(file, size);
		uint8_t *const result = join(&out);
		if (out.size >= size)
			fail("round %d: %zu bytes became %zu", round, size, out.size);
		if (!want.fine)
			fail("round %d: libjpeg refuses this file", round);
		else {
			progressive = check_result(result, out.size, &want, round, damaged);
			if (found.width != want.w || found.height != want.h || (!damaged && found.turned != (want.orientation >= 5)))
				fail("round %d: wrong size", round);
		}
		/* Once more: nothing gets larger */
		Output again = { 0 };
		const int more = jpeg_repack(result, out.size, ways, &again, &found);
		if (more != 409 && (more || again.size >= out.size))
			fail("round %d: status %d for a repacked file, %zu bytes after %zu", round, more, again.size, out.size);
		if (!damaged) {
			before += size;
			after += out.size;
			sequential += !progressive;
		}
		output_clear(&again);
		free(result);
		free(want.pixels);
	} else if (!damaged && status != 409)
		fail("round %d: status %d for a valid file with %zu bytes", round, status, size);
	output_clear(&out);
	return !status;
}

static void
change(uint8_t *file, int at)
{
	const int value = some(256), used = strlen(changes);
	snprintf(changes + used, sizeof(changes) - used, " %d:%d>%d (behind %02x %02x %02x)", at, file[at], value, at > 2 ? file[at - 3] : 0, at > 1 ? file[at - 2] : 0, at ? file[at - 1] : 0);
	file[at] = value;
}

int
main(int argc, char **argv)
{
	const int n = rounds(argc, argv, 1500);
	for (int round = 0; round < n; round++) {
		uint8_t *file;
		const size_t size = random_file(&file);
		if (!size) {
			free(file);
			continue;
		}
		files++;
		smaller_files += try_file(file, size, round, 0);
		/* Cut off, or with other bytes */
		if (some(2)) {
			if (try_file(file, some(size), round, 1))
				fail("round %d: repacked a file without its end", round);
		} else {
			*changes = 0;
			for (int i = 1 + some(4); i-- > 0;)
				change(file, some(some(2) ? size : smaller(size, 700)));
			damaged_files++;
			damaged_repacked += try_file(file, size, round, 1);
		}
		free(file);
	}
	printf("%ld files, %ld of them are smaller now (%.1f %% of their bytes, %ld sequential), %ld with other bytes, %ld of them repacked\n", files, smaller_files, 100 * after / before, sequential,
		damaged_files, damaged_repacked);
	return finish();
}
