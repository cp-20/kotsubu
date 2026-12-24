/* What the proofs assume about libjpeg. If something is wrong with the data, it calls longjmp(). For
 * a proof, setjmp() returns any number, and then the functions behind it always return. */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <jpeglib.h>

int nondet_int(void);
unsigned nondet_unsigned(void);

struct jpeg_error_mgr *
jpeg_std_error(struct jpeg_error_mgr *errors)
{
	return errors;
}

void
jpeg_CreateDecompress(j_decompress_ptr c, int version, size_t size)
{
	(void) version;
	__CPROVER_precondition(size == sizeof(*c) && __CPROVER_w_ok(c, size), "jpeg_create_decompress writes to its structure");
}

void
jpeg_destroy_decompress(j_decompress_ptr c)
{
	(void) c;
}

void
jpeg_abort_decompress(j_decompress_ptr c)
{
	(void) c;
}

/* The functions for the headers and rows read all of the data. */
void
jpeg_mem_src(j_decompress_ptr c, const unsigned char *data, unsigned long size)
{
	(void) c;
	__CPROVER_precondition(__CPROVER_r_ok(data, size), "jpeg_mem_src gets data");
}

int
jpeg_read_header(j_decompress_ptr c, boolean needs_picture)
{
	(void) needs_picture;
	c->num_components = nondet_int();
	c->data_precision = nondet_int();
	c->image_width = nondet_unsigned();
	c->image_height = nondet_unsigned();
	return nondet_int();
}

boolean
jpeg_start_decompress(j_decompress_ptr c)
{
	c->output_width = nondet_unsigned();
	c->output_height = nondet_unsigned();
	c->output_components = nondet_int();
	c->output_scanline = nondet_unsigned();
	return nondet_int();
}

/* It writes no more than the samples of a row. */
JDIMENSION
jpeg_read_scanlines(j_decompress_ptr c, JSAMPARRAY rows, JDIMENSION count)
{
	const size_t bytes = (size_t) c->output_width * c->output_components;
	__CPROVER_precondition(count == 1 && __CPROVER_w_ok(rows[0], bytes), "jpeg_read_scanlines writes a row");
	__CPROVER_havoc_slice(rows[0], bytes);
	c->output_scanline = nondet_unsigned();
	return nondet_unsigned();
}
