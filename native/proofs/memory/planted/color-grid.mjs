// When a JPEG file, also one inside TIFF, can keep a single color for four pixels.
import { calls, gives, writes } from "./reasons.mjs";

const reader = (what, name, from, to, reason = gives) => [what, "jpeg-reader.c", name, from, to, reason];
export default [
    reader("a resized picture can share colors", "start_picture", "!img->resized && shares_colors(r)", "shares_colors(r)"),
    reader("one of the two color planes is enough for sharing", "start_picture", "2 * r->component[2].h <= r->most_h && 2 * r->component[2].v <= r->most_v", "1", "both colors have at most one sample in two by two pixels"),
    reader("the first scan starts with half as many colors", "first_scan", "if ((status = start_picture(r, img))", "img->whole_colors = 0;\n\tif ((status = start_picture(r, img))"),
    reader("the headers lose the choice of the first scan", "read_headers", "if ((status = first_scan(r, img)))", "img->whole_colors = 0;\n\tif ((status = first_scan(r, img)))"),
    reader("the scan ignores shared colors", "jpeg_reader_read", "int status = read_headers(r, img);", "int status = read_headers(r, img); img->shares = 0;"),
    ["the JPEG reader loses the number of colors", "codecs.c", "read_jpeg", "jpeg_reader_free(reader);", "jpeg_reader_free(reader); img->shares = 0;", gives],
    ["every JPEG file gets one color for four pixels", "codecs.c", "decode_still", "return read_jpeg(img);", "return img->whole_colors = 0, read_jpeg(img);", gives],
    ["the TIFF reader only takes the pixels of a JPEG file", "tiff-jpeg.c", "read_as_file", "img->shares = from->shares;", "", gives],
    ["a TIFF fallback halves the colors", "tiff-jpeg.c", "tiff_jpeg_picture", "if (t->joined || !is_usual(t))", "img->whole_colors = 0;\n\tif (t->joined || !is_usual(t))", gives],
    ["the TIFF picture forgets the color planes", "tiff-reader.c", "read_tiff_picture", "free(file);\n\treturn status;", "free(file); img->shares = 0;\n\treturn status;", gives],
    ["all TIFF files can share colors", "tiff-reader.c", "decode_tiff", "return read_tiff_picture(img, &t);", "img->may_share = 1; return read_tiff_picture(img, &t);", writes],
    ["the reader can share colors even at fine settings", "complete/codec.c", "read_file", "img->may_share = config->colors == COLORS_AUTO;", "img->may_share = 1;", gives],
    ["the JPEG writer asks for full planes after the reader shared colors", "complete/codec.c", "write_jpeg", ".halved = HALVED(img, config)", ".halved = !WANTS_FINE(config->quality, config->colors)", calls("jpeg_write_planes")],
    ["an embedded picture can change the color setting", "complete/codec.c", "read_first_picture", "const int status = img->len && img->src[0] == 'G' ?", "img->whole_colors = 0; const int status = img->len && img->src[0] == 'G' ?", gives],
    ["an embedded picture allows the JPEG reader to halve its colors", "complete/codec.c", "decode_picture", ".frames = 1, .target = RGBA_OUT };", ".frames = 1, .target = RGBA_OUT, .whole_colors = 1, .may_share = 1 };", calls("read_first_picture")],

    // How the raster module hands an image to a separate writer
    reader("the new plane target can force shared colors", "start_picture", "if (img->shares)\n\t\timg->whole_colors = 0;", "if (img->shares || img->target == AVIF_OUT)\n\t\timg->whole_colors = 0;"),
    ["the sample output still owns its planes after handing them off", "complete/codec.c", "write_samples", "img->planes = NULL;", "(void) planes;", gives],
    ["the sample output appends one byte beyond the planes", "complete/codec.c", "write_samples", "output_take(out, planes, size)", "output_take(out, planes, size + 1)", calls("output_take")],
    ["the sample output interchanges full and subsampled colors", "complete/codec.c", "write_samples", "img->whole_colors ? GIVES_WHOLE : GIVES_HALVED", "img->whole_colors ? GIVES_HALVED : GIVES_WHOLE", gives],
    ["the sample output drops an existing result flag", "complete/codec.c", "write_samples", "img->general |= img->whole_colors", "img->general = img->whole_colors", gives],
    ["a plane buffer is sent to the RGBA writer", "complete/codec.c", "encode_still", "return write_samples(img, out);", "return img->planes ? write_pixels(img, out) : write_samples(img, out);", calls("write_pixels")],
    ["still encoding reports success without handing off the planes", "complete/codec.c", "encode_still", "return write_samples(img, out);", "return img->planes ? 0 : write_samples(img, out);", gives],
    ["sample conversion reads a byte past a short input", "complete/codec.c", "proxy_convert", ".src = data, .len = len, .type = rw || !len ? 0 : data[0]", ".src = data, .len = len, .type = rw || !len ? 0 : data[target == AVIF_OUT]", "pointer outside object bounds"],
    ["a drawing gives the same buffer as both pixels and planes", "complete/codec.c", "svg_convert", "img.frame = (uint8_t *) g.pixels;", "img.frame = img.planes = (uint8_t *) g.pixels;", calls("encode_still")],
];
