// Mistakes in the copies of lossless WebP pictures, with the reason why a proof has to refuse each one: see ../planted.mjs
import { gives, value } from "./reasons.mjs";

const file = "vp8l-symbols.c";
export default [
    ["a step loads its second vector before it has stored the first one", file, "copy_part",
        "store_vector(pixels, to, i, 0, load_vector(pixels, source, i, 0, room), room);\n\t\tstore_vector(pixels, to, i, 16, load_vector(pixels, source, i, 16, room), room);",
        "const vec first = load_vector(pixels, source, i, 0, room), second = load_vector(pixels, source, i, 16, room);\n\t\tstore_vector(pixels, to, i, 0, first, room);\n\t\tstore_vector(pixels, to, i, 16, second, room);", value],
    ["the last byte of a copy can be missing", file, "copy_part", "i += 32;\n\t} while (i < count);", "i += 32;\n\t} while (i + 1 < count);", value],
    ["the second vector of a step begins one byte too early", file, "copy_part", "load_vector(pixels, source, i, 16, room)", "load_vector(pixels, source, i, 15, room)", value],
    ["a short distance goes on after a whole vector", file, "repeat_part", "i < count; i += period)", "i < count; i += 16)", value],
    ["a short distance repeats another number of bytes", file, "repeat_part", "wasm_v128_load(repeats[distance])", "wasm_v128_load(repeats[distance ^ 1])", value],
    ["a copy from the end of the lap before begins one byte too late", file, "put_copy", "out + s->lap - distance : out - distance;", "out + s->lap - distance + 1 : out - distance;", gives],
    ["whole vectors copy from distances below 16", file, "put_copy", "if (distance >= 16)\n\t\tcopy_part(b->pixels", "if (distance >= 8)\n\t\tcopy_part(b->pixels", gives],
    ["a copy from the first byte comes from the lap before", file, "put_copy", "const uint32_t from = distance > out ?", "const uint32_t from = distance >= out ?", gives],
    ["a far distance is one pixel too large", file, "read_copy", "any_at(&s->near[number & 127]) : (number - 120) * each", "any_at(&s->near[number & 127]) : (number - 119) * each", gives],
    ["the extra bits of a length are read again", file, "read_copy", "\tbits >>= more;\n\tconst uint32_t far = find_entry(codes_of(b, l, style, wide)", "\tconst uint32_t far = find_entry(codes_of(b, l, style, wide)", gives],
    ["the farthest distances read one bit too few", file, "read_copy", "TWO(16), TWO(17), TWO(18) };", "TWO(16), TWO(17), TWO(17) };", gives],
];
