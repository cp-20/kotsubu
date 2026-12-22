/* libjpeg-turbo has three scanline APIs. Predictive JPEG returns
 * native components and can use any precision from 2 to 16 bits. */
static inline uint8_t
clamp_sample(int n)
{
	return n < 0 ? 0 : n > 255 ? 255 : n;
}

static int
jpeg_extended_row(j_decompress_ptr c, uint8_t *buf, uint8_t *dst)
{
	const int bits = c->data_precision;
	if (bits > 12) {
		J16SAMPROW row = (J16SAMPROW) buf;
		if (jpeg16_read_scanlines(c, &row, 1) != 1)
			return 0;
	}
	else if (bits > 8) {
		J12SAMPROW row = (J12SAMPROW) buf;
		if (jpeg12_read_scanlines(c, &row, 1) != 1)
			return 0;
	}
	else if (jpeg_read_scanlines(c, &buf, 1) != 1)
		return 0;

	const unsigned peak = (1u << bits) - 1;
	const int n = c->output_components;
	if (n != 1 && n != 3 && n != 4)
		return 0;
	for (unsigned x = 0; x < c->output_width; x++, dst += 4) {
		uint8_t v[4] = { 0, 0, 0, 255 };
		for (int i = 0; i < n; i++) {
			unsigned off = x * n + i;
			uint16_t sample;
			if (bits <= 8)
				sample = buf[off];
			else
				memcpy(&sample, buf + 2 * off, 2);
			v[i] = (sample * 255u + peak / 2) / peak;
		}
		if (n == 1)
			v[1] = v[2] = v[0];
		else if (c->out_color_space == JCS_RGB) {
			uint8_t r = v[0];
			v[0] = v[2];
			v[2] = r;
		}
		else if (c->out_color_space == JCS_YCbCr || c->out_color_space == JCS_YCCK) {
			int y = v[0], cb = v[1] - 128, cr = v[2] - 128;
			uint8_t b = clamp_sample(y + ((116130 * cb + 32768) >> 16));
			uint8_t g = clamp_sample(y + ((-22554 * cb - 46802 * cr + 32768) >> 16));
			uint8_t r = clamp_sample(y + ((91881 * cr + 32768) >> 16));
			v[0] = n == 4 ? 255 - r : b;
			v[1] = n == 4 ? 255 - g : g;
			v[2] = n == 4 ? 255 - b : r;
		}
		memcpy(dst, v, 4);
	}
	return 1;
}
