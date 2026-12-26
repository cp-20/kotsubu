// Mistakes between the chunks of a PNG file and the decompressor, and in what the chunks say, see ../planted.mjs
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

    ["red and blue of a palette are exchanged", file, "read_palette", "0xff000000 | data[3 * i] << 16 | data[3 * i + 1] << 8 | data[3 * i + 2]", "0xff000000 | data[3 * i + 2] << 16 | data[3 * i + 1] << 8 | data[3 * i]"],
    ["the last color of a palette is forgotten", file, "read_palette", "n / 3 : 1u << r->depth;\n", "n / 3 : (1u << r->depth) - 1;\n"],
    ["indices without a color are transparent", file, "read_palette", "\t\tr->table[i] = 0xff000000;\n", "\t\tr->table[i] = 0;\n"],
    ["the next level of gray is transparent", file, "read_transparency", "data[1] & (r->entries - 1)", "(data[1] + 1) & (r->entries - 1)"],
    ["the upper byte of a transparent sample counts", file, "read_transparency", "r->key[i] = data[2 * i + 1];", "r->key[i] = data[2 * i];"],
    ["alpha values belong to the color behind them", file, "read_transparency", "(uint32_t) data[i] << 24;", "(uint32_t) data[i ? i - 1 : 0] << 24;"],
    ["palettes can have 16 bits", file, "read_image_header", "{ 31, 0, 24, 15, 24, 0, 24 }", "{ 31, 0, 24, 31, 24, 0, 24 }"],
    ["white is a little too dark in pictures with few levels", file, "read_image_header", "i * (255 / (r->entries - 1))", "i * (256 / r->entries)"],
    ["all sRGB chunks count", file, "read_info_chunk", "r->known |= n == 1 && data[0] <= 3;", "r->known = 1;"],
    ["a gamma of 0.5 doesn't count", file, "read_info_chunk", "(gamma > 47847 && gamma <= 10000000)", "(gamma > 50000 && gamma <= 10000000)"],
    ["the last profile counts", file, "read_info_chunk", "type == ICCP && !r->profile_size", "type == ICCP"],
    ["an animation is read like a picture", file, "read_info", "r->moving && !r->framed ? 416 : 0;", "0;"],
    ["the header can come twice", file, "read_info", "(type == IHDR) != (r->pos == 8)", "(r->pos == 8 && type != IHDR)"],
    ["a profile can lack its last byte", file, "png_read_profile", "ZLIB_END && had == size)", "ZLIB_END && had + 1 >= size)"],
    ["the first bytes of a profile are gone", file, "png_read_profile", "\t\t\tmemcpy(profile, start, had);\n", "\t\t\tmemcpy(profile, start, had - 1);\n"],
    ["the name of a profile can have 80 bytes", file, "profile_data", "at == 80 || at + 2", "at + 2"],
    ["the table of a profile counts without its header", file, "is_profile", "<= (size - 132) / 12;", "<= size / 12;"],
];

const program = "proofs/memory/png-info.h";
export const programs = [
    ["a type with three samples can have few bits", program, "Spec.PngInfoSame", "((type) == 0 || (type) == 3) && (", "((type) % 3 == 0) && ("],
    ["the green of a palette is its blue", program, "Spec.PngInfoSame", "256u * data[3 * PNG_COLOR + 1]", "256u * data[3 * PNG_COLOR + 2]"],
    ["a transparent level doesn't matter", program, "Spec.PngInfoSame", "png_info_level(now.depth, data[1]) ?", "256u ?"],
    ["profiles with a longer table than they say", program, "Spec.PngProfileSame", "parts <= (size - 132) / 12", "parts <= size / 12"],
    ["a name with 80 bytes", program, "Spec.PngProfileSame", "name && name < 80 &&", "name && name <= 80 &&"],
];
