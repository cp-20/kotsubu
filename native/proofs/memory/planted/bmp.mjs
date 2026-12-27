// Mistakes in the reader of BMP files, and in what comes behind it: see ../planted.mjs
import { value } from "./reasons.mjs";

const accepts = "the reader accepts the bitmap with the right layout";
export default [
    ["no bitmap can have 7 rows", "bmp.c", "bitmap_header", "	if (w > 8192 || h > 8192 || w * h > MOST_BITMAP)", "	if (w > 8192 || h > 8192 || h == 7 || w * h > MOST_BITMAP)", accepts],
    ["no BMP file can have 7 rows", "codecs.c", "read_bmp", "		status = dimensions(img, b.w, b.h);\n	if (status)\n		return status;\n	img->general = 1;", "		status = dimensions(img, b.w, b.h);\n	if (status || b.h == 7)\n		return status ? status : 413;\n	img->general = 1;", value],
    ["a BMP file with 7 rows is damaged", "codecs.c", "read_bmp", "	return status ? status : from_pixels(img, b.w, b.h, 1, b.fields[3].most > 0);", "	return status ? status : b.h == 7 ? 422 : from_pixels(img, b.w, b.h, 1, b.fields[3].most > 0);", value],
    ["the reader calls a bitmap with 7 rows too large", "bmp.c", "read_bitmap", "	if (w > 8192 || h > 8192 || w * h > MOST_BITMAP)", "	if (w > 8192 || h > 8192 || h == 7 || w * h > MOST_BITMAP)", value],
    ["a color profile with 1000 bytes is too large", "complete/codec.c", "save_profile", "	uint8_t *const copy = malloc(planned(n, PLAN_PROFILE));\n	if (!copy)", "	uint8_t *const copy = malloc(planned(n, PLAN_PROFILE));\n	if (!copy || n == 1000)", value],
];
