/* What libjpeg-turbo reads in JPEG files, and its encoder with all settings. libjpeg.mjs calls these functions. */
#include <emscripten.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jpeglib.h>

typedef struct {
	struct jpeg_error_mgr manager;
	jmp_buf stop;
	char warnings[1024];           /* the first ones, as a list of texts */
} Errors;

static void
give_up(j_common_ptr c)
{
	longjmp(((Errors *) c->err)->stop, 1);
}

static void
hear(j_common_ptr c, int level)
{
	Errors *const e = (Errors *) c->err;
	if (level >= 0)
		return;
	e->manager.num_warnings++;
	char text[JMSG_LENGTH_MAX];
	e->manager.format_message(c, text);
	const size_t used = strlen(e->warnings);
	if (used + strlen(text) + 4 <= sizeof(e->warnings))
		sprintf(e->warnings + used, "%s\"%s\"", used ? "," : "", text);
}

static void
listen_to(Errors *e)
{
	jpeg_std_error(&e->manager);
	e->manager.error_exit = give_up;
	e->manager.emit_message = hear;
	e->warnings[0] = 0;
}

/* ---- Reading ---- */

/* Does the file have all bits of all levels? */
static int
complete(j_decompress_ptr c)
{
	for (int i = 0; c->progressive_mode && i < c->num_components; i++)
		for (int k = 0; k < 64; k++)
			if (c->coef_bits[i][k])
				return 0;
	return 1;
}

static void
show_component(FILE *out, j_decompress_ptr c, jpeg_component_info *part, jvirt_barray_ptr levels)
{
	fprintf(out, "{\"across\":%d,\"down\":%d,\"squares\":[%u,%u],\"steps\":[",
		part->h_samp_factor, part->v_samp_factor, part->width_in_blocks, part->height_in_blocks);
	for (int i = 0; part->quant_table && i < 64; i++)
		fprintf(out, "%s%d", i ? "," : "", part->quant_table->quantval[i]);
	fprintf(out, "],\"levels\":[");
	for (JDIMENSION y = 0; y < part->height_in_blocks; y++) {
		JBLOCKROW row = c->mem->access_virt_barray((j_common_ptr) c, levels, y, 1, FALSE)[0];
		for (JDIMENSION x = 0; x < part->width_in_blocks; x++) {
			fprintf(out, x || y ? ",[" : "[");
			for (int i = 0; i < 64; i++)
				fprintf(out, "%s%d", i ? "," : "", row[x][i]);
			fprintf(out, "]");
		}
	}
	fprintf(out, "]}");
}

/* The headers and all levels as JSON: { w, h, bits, progressive, scans, complete, space, adobe, warnings, components }, or
 * { error, warnings }. A component has across, down, steps, squares and levels, like those of native/proofs/Show.lean. */
EMSCRIPTEN_KEEPALIVE char *
levels_of(const uint8_t *file, int length)
{
	static const char *const names[] = { "unknown", "gray", "rgb", "ycc", "cmyk", "ycck" };
	struct jpeg_decompress_struct c;
	Errors errors;
	char *text = NULL;
	size_t size = 0;
	FILE *volatile out = open_memstream(&text, &size);
	listen_to(&errors);
	c.err = &errors.manager;
	jpeg_create_decompress(&c);
	if (setjmp(errors.stop)) {
		char fault[JMSG_LENGTH_MAX];
		errors.manager.format_message((j_common_ptr) &c, fault);
		rewind(out);
		fprintf(out, "{\"error\":\"%s\",\"warnings\":[%s]}%c", fault, errors.warnings, 0);
	}
	else {
		jpeg_mem_src(&c, file, length);
		jpeg_read_header(&c, TRUE);
		const J_COLOR_SPACE space = c.jpeg_color_space;
		const int adobe = c.saw_Adobe_marker;
		jvirt_barray_ptr *const levels = jpeg_read_coefficients(&c);
		fprintf(out, "{\"w\":%u,\"h\":%u,\"bits\":%d,\"progressive\":%s,\"scans\":%d,\"complete\":%s,\"space\":\"%s\",\"adobe\":%s,\"components\":[",
			c.image_width, c.image_height, c.data_precision, c.progressive_mode ? "true" : "false", c.input_scan_number,
			complete(&c) ? "true" : "false", names[space <= JCS_YCCK ? space : 0], adobe ? "true" : "false");
		for (int i = 0; i < c.num_components; i++) {
			if (i)
				fprintf(out, ",");
			show_component(out, &c, &c.comp_info[i], levels[i]);
		}
		jpeg_finish_decompress(&c);
		fprintf(out, "],\"warnings\":[%s]}%c", errors.warnings, 0);
	}
	jpeg_destroy_decompress(&c);
	fclose(out);
	return text;
}

/* The samples of all components for each pixel, with 16 bits. Those of smaller components are repeated. Or NULL */
EMSCRIPTEN_KEEPALIVE int16_t *
samples_of(const uint8_t *file, int length)
{
	struct jpeg_decompress_struct c;
	Errors errors;
	int16_t *volatile samples = NULL;
	listen_to(&errors);
	c.err = &errors.manager;
	jpeg_create_decompress(&c);
	if (setjmp(errors.stop)) {
		free(samples);
		samples = NULL;
	}
	else {
		jpeg_mem_src(&c, file, length);
		jpeg_read_header(&c, TRUE);
		c.out_color_space = c.jpeg_color_space;
		c.do_fancy_upsampling = c.do_block_smoothing = FALSE;
		c.dct_method = JDCT_ISLOW;
		jpeg_start_decompress(&c);
		const size_t stride = c.output_width * c.output_components;
		samples = malloc(2 * stride * c.output_height);
		while (c.output_scanline < c.output_height) {
			int16_t *row = samples + stride * c.output_scanline;
			if (c.data_precision == 12)
				jpeg12_read_scanlines(&c, &row, 1);
			else {
				JSAMPROW bytes = (JSAMPROW) row;
				jpeg_read_scanlines(&c, &bytes, 1);
				for (size_t i = stride; i--;)
					row[i] = bytes[i];
			}
		}
		jpeg_finish_decompress(&c);
	}
	jpeg_destroy_decompress(&c);
	return samples;
}

/* ---- Writing ---- */

/* A file from samples with 16 bits, or NULL. `count` components have a space of libjpeg, and pairs of sampling factors.
 * Each scan has nine numbers: how many components, four of them, and Ss, Se, Ah and Al. `optimize`: 1 for the best Huffman
 * codes, and 2 for arithmetic coding with conditions that aren't the usual ones. The file starts with its length. */
EMSCRIPTEN_KEEPALIVE uint8_t *
file_of(const uint16_t *samples, int w, int h, int count, int bits, int space, int quality, const uint8_t *factors, int restart, int optimize,
	const uint8_t *scans, int scan_count)
{
	struct jpeg_compress_struct c;
	Errors errors;
	jpeg_scan_info script[128];
	unsigned char *data = NULL;
	unsigned long size = 0;
	uint8_t *volatile out = NULL;
	listen_to(&errors);
	c.err = &errors.manager;
	jpeg_create_compress(&c);
	if (!setjmp(errors.stop)) {
		jpeg_mem_dest(&c, &data, &size);
		c.image_width = w;
		c.image_height = h;
		c.input_components = count;
		c.in_color_space = count == 1 ? JCS_GRAYSCALE : count == 3 ? JCS_RGB : JCS_CMYK;
		c.data_precision = bits;
		jpeg_set_defaults(&c);
		jpeg_set_colorspace(&c, space);
		jpeg_set_quality(&c, quality, TRUE);
		for (int i = 0; i < count; i++) {
			c.comp_info[i].h_samp_factor = factors[2 * i];
			c.comp_info[i].v_samp_factor = factors[2 * i + 1];
		}
		c.restart_interval = restart;
		c.optimize_coding = optimize == 1 || bits == 12;
		c.arith_code = optimize == 2;
		for (int i = 0; c.arith_code && i < NUM_ARITH_TBLS; i++) {
			c.arith_dc_L[i] = i & 1;
			c.arith_dc_U[i] = 1 + i % 5;
			c.arith_ac_K[i] = 5 + 3 * (i & 3);
		}
		for (int i = 0; i < scan_count; i++, scans += 9)
			script[i] = (jpeg_scan_info) { scans[0], { scans[1], scans[2], scans[3], scans[4] }, scans[5], scans[6], scans[7], scans[8] };
		if (scan_count) {
			c.scan_info = script;
			c.num_scans = scan_count;
		}
		jpeg_start_compress(&c, TRUE);
		uint8_t row[4 * 4096];
		for (int y = 0; y < h; y++) {
			const uint16_t *const from = samples + (size_t) w * count * y;
			if (bits == 12) {
				J12SAMPROW rows = (J12SAMPROW) from;
				jpeg12_write_scanlines(&c, &rows, 1);
				continue;
			}
			for (int i = 0; i < w * count; i++)
				row[i] = from[i];
			JSAMPROW rows = row;
			jpeg_write_scanlines(&c, &rows, 1);
		}
		jpeg_finish_compress(&c);
		out = malloc(4 + size);
		*(uint32_t *) out = size;
		memcpy(out + 4, data, size);
	}
	jpeg_destroy_compress(&c);
	free(data);
	return out;
}
