// Mistakes between the chunks of a PNG file and the decompressor, see ../planted.mjs
const file = "png-reader.c";
export default [
    ["the last byte of a part is offered twice", file, "read_pixels", "\t\t\tr->fed = size;\n", "\t\t\tr->fed = size - 1;\n"],
    ["a part counts as read although the output was full", file, "read_pixels", "if (result == ZLIB_MORE)\n", "if (result == ZLIB_MORE || result == ZLIB_FULL)\n"],
    ["the same part has one byte less the second time", file, "read_pixels", "size - r->fed, r->window, &r->out", "size - r->fed - (size - r->fed > 1 && !r->z->waits), r->window, &r->out"],
    ["a part begins one byte too late", file, "read_pixels", "zlib_read(r->z, data + r->fed, size - r->fed", "zlib_read(r->z, data + r->fed + 1, size - r->fed - 1"],
    ["the window keeps one byte of the history too few", file, "keep_history", "r->out > ZLIB_HISTORY ? r->out - ZLIB_HISTORY : 0", "r->out > ZLIB_HISTORY ? r->out - ZLIB_HISTORY + 1 : 0"],
    ["the checksum of a chunk is image data, too", file, "read_image_data", "size = n < have ? n : have;", "size = n + 4 < have ? n + 4 : have;"],
    ["the data of a chunk begins with its type", file, "read_image_data", "read_pixels(r, chunk + 8, size)", "read_pixels(r, chunk + 4, size)"],
    ["the next chunk continues where the last one has ended", file, "read_image_data", "\t\tr->fed = 0;\n", "\t\tr->fed = type == IDAT ? r->fed : 0;\n"],
    ["a chunk is skipped after a full ring", file, "read_image_data", "\t\t\tif (status)\n\t\t\t\treturn status;\n", "\t\t\tif (status) {\n\t\t\t\tr->pos += status == RING_FULL && n + 4 <= have ? n + EMPTY_CHUNK : 0;\n\t\t\t\treturn status;\n\t\t\t}\n"],
];
