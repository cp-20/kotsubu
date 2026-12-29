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
];
