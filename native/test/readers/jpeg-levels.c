/* What libjpeg-turbo reads in JPEG files, as JSON: jpeg-levels FILE...
 *
 * Prints a line for each file: {"w", "h", "bits", "progressive", "scans",
 * "complete", "space", "adobe", "warnings", "components"}, or {"error"}. A
 * component has "across", "down", "steps", "squares" and "levels", like those of
 * native/proofs/Show.lean. */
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
show_component(j_decompress_ptr c, jpeg_component_info *part, jvirt_barray_ptr levels)
{
	printf("{\"across\":%d,\"down\":%d,\"squares\":[%u,%u],\"steps\":[",
		part->h_samp_factor, part->v_samp_factor, part->width_in_blocks, part->height_in_blocks);
	for (int i = 0; part->quant_table && i < 64; i++)
		printf("%s%d", i ? "," : "", part->quant_table->quantval[i]);
	printf("],\"levels\":[");
	for (JDIMENSION y = 0; y < part->height_in_blocks; y++) {
		JBLOCKROW row = c->mem->access_virt_barray((j_common_ptr) c, levels, y, 1, FALSE)[0];
		for (JDIMENSION x = 0; x < part->width_in_blocks; x++) {
			printf(x || y ? ",[" : "[");
			for (int i = 0; i < 64; i++)
				printf("%s%d", i ? "," : "", row[x][i]);
			printf("]");
		}
	}
	printf("]}");
}

static void
show(FILE *file)
{
	struct jpeg_decompress_struct c;
	Errors errors = { .warnings = "" };
	c.err = jpeg_std_error(&errors.manager);
	errors.manager.error_exit = give_up;
	errors.manager.emit_message = hear;
	jpeg_create_decompress(&c);
	if (setjmp(errors.stop)) {
		char text[JMSG_LENGTH_MAX];
		errors.manager.format_message((j_common_ptr) &c, text);
		printf("{\"error\":\"%s\",\"warnings\":[%s]}\n", text, errors.warnings);
	}
	else {
		jpeg_stdio_src(&c, file);
		jpeg_read_header(&c, TRUE);
		const J_COLOR_SPACE space = c.jpeg_color_space;
		const int adobe = c.saw_Adobe_marker;
		jvirt_barray_ptr *const levels = jpeg_read_coefficients(&c);
		static const char *const names[] = { "unknown", "gray", "rgb", "ycc", "cmyk", "ycck" };
		printf("{\"w\":%u,\"h\":%u,\"bits\":%d,\"progressive\":%s,\"scans\":%d,\"complete\":%s,\"space\":\"%s\",\"adobe\":%s,\"components\":[",
			c.image_width, c.image_height, c.data_precision, c.progressive_mode ? "true" : "false", c.input_scan_number,
			complete(&c) ? "true" : "false", names[space <= JCS_YCCK ? space : 0], adobe ? "true" : "false");
		for (int i = 0; i < c.num_components; i++) {
			if (i)
				printf(",");
			show_component(&c, &c.comp_info[i], levels[i]);
		}
		jpeg_finish_decompress(&c);
		printf("],\"warnings\":[%s]}\n", errors.warnings);
	}
	jpeg_destroy_decompress(&c);
}

int
main(int count, char **names)
{
	for (int i = 1; i < count; i++) {
		FILE *const file = fopen(names[i], "rb");
		if (!file)
			return 1;
		show(file);
		fclose(file);
	}
	return 0;
}
