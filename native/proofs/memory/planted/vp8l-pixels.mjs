// Mistakes in the loops for lossless WebP pictures, see ../planted.mjs
import { calls, gives, keeps, value } from "./reasons.mjs";

const symbols = "vp8l-symbols.c", picture = "vp8l-picture.c", codes = "vp8l-codes.c";
export default [
    // Copies
    ["a copy loads all vectors before it stores one", symbols, "copy_part",
        "store_vector(pixels, to, i, 0, load_vector(pixels, source, i, 0, room), room THESE_PLACES);\n\t\tstore_vector(pixels, to, i, 16, load_vector(pixels, source, i, 16, room), room THESE_PLACES);",
        "const vec a = load_vector(pixels, source, i, 0, room), c = load_vector(pixels, source, i, 16, room);\n\t\tstore_vector(pixels, to, i, 0, a, room THESE_PLACES);\n\t\tstore_vector(pixels, to, i, 16, c, room THESE_PLACES);", value],
    ["the last byte of a copy is missing", symbols, "copy_part", "\t} while (i < count);\n", "\t} while (i + 1 < count);\n", value],
    ["the second vector of a copy comes from one byte before", symbols, "copy_part", "store_vector(pixels, to, i, 16, load_vector(pixels, source, i, 16, room)", "store_vector(pixels, to, i, 16, load_vector(pixels, source, i, 15, room)", value],
    ["the last vector of a copy that fills the cache comes from one byte before", symbols, "copy_and_remember", "load_vector(pixels, source, i, 48, room)", "load_vector(pixels, source, i, 47, room)", value],
    ["the colors of a copy are looked for one entry too far in the cache", symbols, "missing_colors", "four_places(cache + 1, wasm_i64x2_extract_lane(cd, 1))", "four_places(cache + 2, wasm_i64x2_extract_lane(cd, 1))", /all bytes of a load can be read/],
    ["a short distance goes on after whole vectors", symbols, "repeat_part", "i < count; i += period)", "i < count; i += 16)", value],
    ["a short distance repeats the bytes of another one", symbols, "repeat_part", "wasm_v128_load(repeats[distance])", "wasm_v128_load(repeats[distance ^ 1])", value],
    ["the source behind the lap is one byte too far", symbols, "put_copy", "out + s->lap - distance : out - distance;", "out + s->lap - distance + 1 : out - distance;", gives],
    ["short distances are copied by vectors", symbols, "put_copy", "\tif (distance >= 16)\n\t\tcopy_part(pixels", "\tif (distance >= 8)\n\t\tcopy_part(pixels", gives],
    ["the first pixel in memory is looked for behind the lap", symbols, "put_copy", "const uint32_t from = distance > out ?", "const uint32_t from = distance >= out ?", gives],
    // Their numbers
    ["far distances are one pixel too large", symbols, "read_copy", "any_at(&s->near[number & 127]) : (number - 120) * each", "any_at(&s->near[number & 127]) : (number - 119) * each", gives],
    ["the extra bits of the length aren't skipped", symbols, "read_copy", "\tbits >>= more;\n\tconst uint32_t far = find_entry(codes_of(b, l, style, wide)", "\tconst uint32_t far = find_entry(codes_of(b, l, style, wide)", gives],
    ["the last distances have the bits of others", symbols, "read_copy", "TWO(16), TWO(17), TWO(18) };", "TWO(16), TWO(17), TWO(17) };", gives],
    ["each copy of colors repeats the pixel in front of it", symbols, "copy_colors", "4 * distance, COLORS_AND_CACHE)", "4 * (distance > 0), COLORS_AND_CACHE)", gives],
    ["the second pixel of a copy that repeats one is black", picture, "copy_pixels", "\t\tpixels[to + i] = pixels[from + i];\n", "\t\tpixels[to + i] = pixels[from + i];\n\tif (from + 1 == to && count > 1)\n\t\tpixels[to + 1] = 0;\n", gives],
    // Codes
    ["the data always ends too early for a list of lengths for distances", codes, "read_prefix_code", "\treturn (take_bits(b, 1) ? read_symbols(b, c, alphabet) : read_lengths(b, c, alphabet)) && !too_far(b);",
        "\tif (take_bits(b, 1))\n\t\treturn read_symbols(b, c, alphabet) && !too_far(b);\n\tconst int right = read_lengths(b, c, alphabet);\n\tif (alphabet == DISTANCES)\n\t\tb->at = last_bit(b) + 1;\n\treturn right && !too_far(b);", gives],
    // Laps
    ["a lap keeps no pixels for copies", picture, "read_picture_rows", "p->at >= p->lap + LONGEST_COPY + (p->done - start)", "p->at >= p->lap + (p->done - start)", calls("start_lap")],
    ["the pixels move back by one byte too much", picture, "move_to_front", "memmove(pixels, pixels + by, n);", "memmove(pixels, pixels + by - 1, n);"],
    ["only as many bytes move back as there are pixels", picture, "start_lap", "(size_t) each * p->at,", "(size_t) p->at,"],
    ["a lap is shorter than the largest distance", picture, "reserve_pixels", "const uint32_t lap = 1 << 20,", "const uint32_t lap = 1 << 19,"],
    ["the loop gets the lap in pixels", picture, "read_part", "s->lap = p->done > p->at ? each * p->lap : 0;", "s->lap = p->done > p->at ? p->lap : 0;"],
    ["the last lap is lost when the loop ends", picture, "leave_loop", "uint32_t i = p->at == p->done ? p->at : p->room;", "uint32_t i = p->at;"],
    ["the simple function takes sources from the place of the copy", picture, "place_pixels", "at < distance ? at + (p->lap - distance)", "at < distance ? at + (p->lap - distance) + 1"],
    ["look-ups write too far behind the next pixel", symbols, "look_up_symbols", "\t\t\tstore32(to, value_); \\\n", "\t\t\tstore32(to + 256, value_); \\\n"],
    // The tables of each tile
    ["the next row begins with the second segment", symbols, "enter_segment", "\t\t\ts->next = 0;\n", "\t\t\ts->next = s->count > 1;\n"],
    ["the next segment keeps the tables of the one before", symbols, "enter_segment", "\t\tl->tables = group_at(s, segments);\n", "", keeps],
    ["segments end where the last one of the row does", symbols, "enter_segment", "l->stop + length : l->until;", "l->stop + 2 * length : l->until;", keeps],
    ["a line of tiles ends one line too late", picture, "read_part", "product(((y >> g->shift) + 1) << g->shift, w)", "product(((y >> g->shift) + 2) << g->shift, w)"],
    ["a line of tiles keeps the segments of the first one", picture, "enter_row", "if ((uint32_t) p->line != line) {", "if (p->line < 0) {"],
    ["the first pixel is always in the first column", picture, "find_column", "s->out - each * x + segments[0].length", "s->out + segments[0].length"],
    ["tiles share a segment if they have the group of the first tile", picture, "add_tile", "tiles[i] != tiles[i - 1]", "tiles[i] != tiles[0]"],
    ["the last tile of a line is as wide as the others", picture, "add_tile", "< w ? start + (1 << g->shift) : w;", "< w ? start + (1 << g->shift) : start + (1 << g->shift);"],
    ["the simple function takes the tile to the right", picture, "read_simple_next", "g->across) + (x >> g->shift);", "g->across) + (x >> g->shift) + 1;"],
    ["a long copy ends in the next row", picture, "read_simple", "\t\t\ty += rows;\n", "\t\t\ty++;\n"],
    // The codeword of each entry
    ["a look-up with two places reads the first one twice", symbols, "join_places", "const uint32_t next = own[i >> size],", "const uint32_t next = own[i],"],
    ["a near distance is the one before it", symbols, "join_distances", "number <= 120 ? near[number] / 4", "number <= 120 ? near[number - 1] / 4"],
    ["the tables of the colors begin with the code for blue", symbols, "build_others", "&codes[ALPHA] only_proof(", "&codes[BLUE] only_proof("],
    ["the next look-up begins at the same bit", symbols, "look_up_symbols", "\t\t\tLOOK(0, bits >> size_) \\\n", "\t\t\tLOOK(0, bits) \\\n"],
    ["the next place in the cache is looked up with the same bits", symbols, "look_up_places", "\t\tnext = bits; \\\n", ""],
    ["rare symbols are always read as green ones", symbols, "read_rare_symbol", "+ places[part], part ? COLOR_ROOM : s->green_room", "+ places[GREEN], part ? COLOR_ROOM : s->green_room"],
    ["the other parts of a color are read from the green one on", symbols, "read_color", "(uint32_t) (l->bits >> (entry & 15)) & ((1u << wide) - 1)", "(uint32_t) l->bits & ((1u << wide) - 1)"],
    ["blue has the code of red", symbols, "put_color", "find_entry(codes + places[i], COLOR_ROOM", "find_entry(codes + places[i == BLUE ? RED : i], COLOR_ROOM"],
    ["the bits behind a copy are those of its extra bits", symbols, "copy_colors", "l->bits = bits >> size >> more;", "l->bits = bits >> size;"],
    ["the codes of a group are read into each other's places", picture, "read_group_codes", "!read_prefix_code(b, &codes[i],", "!read_prefix_code(b, &codes[i ^ (i < 2)],"],
    ["a group gets the codes of another part", picture, "build_codes", "cached_colors(p) : 0), &codes[i] only_proof(", "cached_colors(p) : 0), &codes[i == BLUE ? RED : i] only_proof("],
    ["the simple function reads the tables of the first slot", picture, "read_simple_next", "(const uint16_t *) (g->tables + offset + g->loop_size)", "(const uint16_t *) (g->tables + g->loop_size)"],
    ["a picture with one group keeps the constant parts of another", picture, "read_other_parts", "if (!p->groups.tiles && p->plain)", "if (p->plain)"],
    // What was written in the same step
    ["the simple function changes a color right after it was written", picture, "place_pixels", "\t\t*to = color;\n", "\t\t*to = color;\n\t\t*to ^= 1;\n"],
    ["the simple function changes the first pixel of a copy", picture, "place_pixels", "\t\tcopy_pixels(pixels, at, from, count only_proof(, p, distance));\n", "\t\tcopy_pixels(pixels, at, from, count only_proof(, p, distance));\n\t\tpixels[at] ^= 1;\n"],
    ["the simple function changes a color from the cache", picture, "place_pixels", "\t\t\t*to = p->cache[(symbol - LITERALS - LENGTHS) & ((1 << MOST_CACHE_BITS) - 1)];\n", "\t\t\t*to = p->cache[(symbol - LITERALS - LENGTHS) & ((1 << MOST_CACHE_BITS) - 1)] ^ 1;\n"],
    // Only the program that runs next to the reader sees these, see vp8l-follow.h.
    ["the simple function doesn't remember a single pixel", picture, "complete_pixels", "\tif (p->cache)\n\t\tremember_pixels(", "\tif (p->cache && count > 1)\n\t\tremember_pixels("],
    ["the simple function takes the number of a distance for the distance", picture, "read_copy_numbers", "*distance = real_distance(number, p->w);", "*distance = number;"],
    ["the simple function remembers all pixels at the place of the first one", picture, "remember_pixels", "\t\tcache[(pixels[i] * 0x1e35a7bdu) >> shift] = pixels[i];", "\t\tcache[(pixels[0] * 0x1e35a7bdu) >> shift] = pixels[i];"],
    // Valid pictures that are refused
    ["a small picture with 7 rows is refused", picture, "read_small_picture", "\t*status = open_cache(b, &small);\n", "\t*status = h == 7 ? 413 : open_cache(b, &small);\n", gives],
    ["a small picture with 7 columns is refused when all is done", picture, "read_tiles", "\tif (!index)\n\t\treturn count;\n", "\tif (index && across == 7) {\n\t\tfree(pixels);\n\t\tg->index = NULL;\n\t\t*status = 413;\n\t\treturn count;\n\t}\n\tif (!index)\n\t\treturn count;\n", gives],
    ["a cache with 7 bits is refused", picture, "open_cache", "\tif (!(p->cache = calloc(CACHE_ENTRIES, sizeof(*p->cache))))\n", "\tif (bits == 7 || !(p->cache = calloc(CACHE_ENTRIES, sizeof(*p->cache))))\n", gives],
    ["a picture with 7 columns is refused", picture, "open_main_picture", "\tif (status) {\n\t\tp->colors = NULL;\n", "\tif (!status && w == 7)\n\t\tstatus = 413;\n\tif (status) {\n\t\tp->colors = NULL;\n", gives],
    ["a picture with 7 groups builds too many again", picture, "groups_fit", "\tif (g->count <= g->slots)\n", "\tif (g->count <= g->slots && g->count != 7)\n", gives],
    ["only half of the tables have room", picture, "reserve_tables", "const uint32_t most = GROUPS_ROOM / g->slot_size;", "const uint32_t most = GROUPS_ROOM / 2 / g->slot_size;", gives],
    ["a transform with tiles of 7 bits is refused", "vp8l-reader.c", "open_transform", "\tif (status)\n\t\treturn status;\n", "\tif (!status && t->kind == CROSS_COLOR && t->shift == 7) {\n\t\tfree(pixels);\n\t\treturn 413;\n\t}\n\tif (status)\n\t\treturn status;\n", gives],
    ["a file with a table and 7 columns is refused", "vp8l-reader.c", "vp8l_open", "\tif (!*status && !(r->rows = ", "\tif (!*status && table && w == 7)\n\t\t*status = 413;\n\tif (!*status && !(r->rows = ", gives],
];
