// passes.mjs only sees the loops that have a mark for it: LOOP() or COUNTS() of contracts.h, or a macro with one of them. This finds the
// others in the C files of the common module, so that a new file can't stay out of the count unnoticed.
import { readFileSync } from "node:fs";
import { dirname, join, posix } from "node:path";

const root = join(import.meta.dirname, "..");

/** Loops that don't need a mark, and why: they have few passes, whatever the file and its pictures are. "file function: loop" */
export const FEW = new Map(Object.entries({
    "At most four components, layers or color tables, or ten blocks of an MCU": [
        "jpeg-levels.h level_row: for (int k = 0; k < parts; k++)", "jpeg-levels.h read_only_scan: for (int k = 0; k < s->parts; k++)",
        "jpeg-levels.h blocks_to_layers: for (int i = 0; i < r->components; i++)", "jpeg-levels.h allocate_layers: for (int i = 0; i < r->components; i++)",
        "jpeg-levels.h first_blocks: for (int i = 0; i < r->components; i++)", "jpeg-levels.h jpeg_layers_read: for (int i = 0; i < r->components; i++)",
        "jpeg-rare.h lossless_row: for (int k = 0; k < parts; k++)", "jpeg-reader.c sequential_row: for (int k = 0; k < parts; k++)",
        "jpeg-reader.c scan_fits: for (int i = 0; i < s->parts; i++)", "jpeg-reader.c start_picture: for (int i = 0; i < r->components; i++)",
        "jpeg-repack.c allocate_tokens: for (int i = 0; i < r->layers; i++)", "jpeg-repack.c write_frame: for (int i = 0; i < r->components; i++)",
        "jpeg-repack.c write_frame: for (int j = i; j-- > 0;)", "jpeg-repack.c write_file: for (int i = 0; i < r->layers; i++)",
        "jpeg-samples.h start_samples: for (int i = 0; i < r->components; i++)", "jpeg-writer.c write_header: for (int t = 0; t < 2 - gray; t++)",
        "jpeg-writer.c write_scan_header: for (int i = 0; i < components; i++)",
    ],
    "The scans of a repacked JPEG file: at most ten for a layer, and 40 for all": [
        "jpeg-repack.c choose_scans: for (int i = 0; i <= most; i++)", "jpeg-repack.c choose_scans: for (int i = 0; i < low; i++)",
        "jpeg-repack.c choose_scans: for (int i = 0, from = 1; i < cuts.bands; i++)", "jpeg-repack.c choose_scans: while (low-- > 0)",
        "jpeg-repack.c make_scans: for (int i = 0; i < n; i++)", "jpeg-repack.c write_file: for (int k = 0; k < most; k++)",
        "jpeg-repack.c write_file: for (int i = 0; i < r->scans; i++)",
    ],
    "A code has at most 257 symbols, and each scan has two of them": [
        "jpeg-repack.c make_code: while (end < 2 * n - 1)", "jpeg-repack.c make_code: for (int i = end - 2; i >= 0; i--)", "jpeg-repack.c make_code: for (int i = 0; i < n; i++)",
        "jpeg-repack.c make_code: while (!of_length[longest])", "vp8l-writer.c count_leaves: for (int i = 1; i < limit; i++)",
    ],
    "At most 255 parts, each with a segment of its own in the file": ["jpeg-repack.c write_meaning: for (int i = 1; i <= d->parts; i++)"],
    "At most 63 zeros in a block, 16 at a time": [
        "jpeg-repack.c put_levels: for (; zeros > 15; zeros -= 16)", "jpeg-repack.c later_tokens: while (run > 15)", "jpeg-writer.c put_rare_level: for (; zeros > 15; zeros -= 16)",
        "jpeg-writer.c put_odd_level: for (; zeros > 15; zeros -= 16)", "jpeg-writer.c put_new_level: for (int next = from, passed = 0; zeros > 15; zeros -= 16, passed -= smaller(passed, 16))",
    ],
    "A square with sides of up to 16 pixels, or two rows of blocks": [
        "jpeg-wide.c usual_samples: for (int v = 0; v < n; v++)", "jpeg-wide.c usual_samples: for (int y = 0; y < n / 2; y++)",
        "jpeg-writer.c make_samples: for (int i = 0; i < per; i++)", "jpeg-writer.c make_levels: for (int y = 0; y < rows_in(w, row); y++)",
        "jpeg-writer.c scan_alone: for (int y = 0; y < down; y++)", "jpeg-writer.c scan_gray: for (int y = 0; y < down; y++)",
        "look.c load_plane: for (int y = 0; y < side; y++)", "look.c load_plane: for (int i = 0; i < side / 4; i++)",
        "vp8/coder.h code_unit: for (int v = 0; v < wide; v++)", "vp8/coder.h code_ranges: for (int i = 0; i < 2 * wide; i++)",
        "vp8/encoder.c large_prediction: for (int y = 0; y < n; y++)", "vp8/encoder.c large_prediction: for (int i = 0; i < 2 * n; i++)",
        "vp8/encoder.c code_large: for (int i = 3; i < 16; i += i < 11 ? 4 : 1)", "vp8/encoder.c put_blocks: for (int i = 0; i < n * n; i++)",
        "vp8/encoder.c put_blocks: for (int y = 0; y < n; y++)", "vp8/encoder.c put_blocks: for (int x = 0; x < n; x++, levels++)", "vp8/encoder.c is_flat: for (int i = 1; i < n; i++)",
    ],
    "At most four transforms, or 16 rows at a time": [
        "vp8l-reader.c undo_transforms: for (int k = take_picture(r, place, count, &negated); k > 0; k--)", "vp8l-reader.c opaque_halves: for (int k = 0; k < 4; k += bits)",
        "vp8l-reader.c find_opaque: for (int i = 0; i < r->count; i++)", "vp8l-reader.c note_tiles: for (int i = 0; i < r->count; i++)",
        "vp8l-reader.c vp8l_open: while (!*status && take_bits(&r->bits, 1))", "vp8l-reader.c find_repeats: for (int i = 0; i < count; i += 4)",
    ],
    "The words and the name of a short color profile": ["profile.c put_words: for (int i = 0; i < count; i++, to += 4)", "profile.c write_short: for (uint32_t i = 0; i < letters; i++)"],
    "Always the same number, or one that the condition names": [
        "jpeg-lanes.h BEGINS: do while (++round < ROUNDS)", "jpeg-lanes.h wide_rounds: do while (++round < ROUNDS)", "png-writer.c try_sample: for (int i = 0; i < bands; i++)",
        "svg/filter.c find_pair: while (count < 2 && read_item(&t, &found[count]) && fabs(found[count]) < 1e30)",
        "svg/filter.c find_matrix: while (count < 20 && read_item(&t, &v[count]) && fabs(v[count]) < 1e30)", "tiff-log.c short_pixel: for (int step = 128; step; step /= 2)",
        "vp8l-any.c refine_factors: for (int step = 8; step >= least_step; step /= 2)", "vp8l-any.c refine_factors: for (int side = -step; side <= step; side += 2 * step)",
        "jpeg-rare.h decide: while (in->range < 1 << 15)",
    ],
    "All of its calls for a file have as many passes together as scan_gif(), and each one goes on where the last one has ended": [
        "gif.c scan_on: while (s->pos < img->len && !s->trailer)",
    ],
    "What is left behind groups of four pixels": ["webp.c keep_last: for (; x < n; x++)"],
    "Up to 1,024 bytes, 16 at a time. Its mark is only for the proof": ["zlib-reader.c copy_behind: do while ((i += 16) < bytes)"],
    "Only the C tests call this": ["zlib-says.h zlib_says_steps: while (n--)"],
}).flatMap(([why, loops]) => loops.map(loop => [loop, why])));

/** The C files that compact.sh compiles, and all headers that they include, relative to native/ */
export function filesOfModule(read = file => readFileSync(join(root, file), "utf8")) {
    const script = read("compact.sh"), files = [];
    // "$here"/{a,b}.c, "$here"/svg/{a,b}.c and "$here/look.c", and the names of the loop for svg/
    for (const [, folder, names] of script.matchAll(/"\$here"\/([\w/]*?)\{([\w,-]+)\}\.c/g)) files.push(...names.split(",").map(name => folder + name + ".c"));
    for (const [, name] of script.matchAll(/"\$here(?:"\/|\/)([\w/-]+\.c)"?/g)) files.push(name);
    files.push(...script.match(/^for name in ([\w ]+); do$/m)[1].split(" ").map(name => `svg/${name}.c`));
    const all = new Set(files.filter(file => !file.startsWith("test/") && file !== "grow.c"));
    for (const file of all) for (const [, other] of read(file).matchAll(/^\s*#\s*include "([^"]+)"/gm)) {
        const path = posix.normalize(posix.join(dirname(file), other));
        try {
            if (!path.startsWith("test/")) read(path), all.add(path);
        } catch {
            // Headers of libraries, and those that the build makes
        }
    }
    return [...all].sort();
}

const empty = text => text.replace(/[^\n]/g, " ");
/** C code without comments and strings, in the same lines */
const plain = text => text.replace(/\/\*[^]*?\*\/|\/\/[^\n]*|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'/g, empty);

function behindBrackets(text, i) {
    for (let depth = 0; i < text.length; i++) {
        if (text[i] === "(") depth++;
        if (text[i] === ")" && !--depth) return i + 1;
    }
    throw new Error("A bracket stays open.");
}

// The compiler unrolls most loops that always have the same number of passes, so these don't count: for (int i = 0; i < 16; i++), also with
// names for numbers, which are in capitals, or with more reasons to stop
const number = String.raw`(?:\d\w*|'.'|[A-Z][A-Z0-9_]*|sizeof\s*\(?[\w *]+\)?|[-+*/() ]|<<)+`;
function isShort(head) {
    const parts = head.slice(head.indexOf("(") + 1, -1).split(";");
    if (!head.startsWith("for") || parts.length !== 3) return false;
    const [first, test, step] = parts, is = (pattern, text) => new RegExp(String.raw`^\s*(?:${pattern})\s*$`).test(text);
    // Up to a number, or down from one
    return !test.includes("||") && test.split("&&").some(one => {
        const [, name, sign] = one.match(new RegExp(String.raw`^\s*(\w+)\s*([<>])=?\s*${number}\s*$`)) ?? [], steps = step.split(",");
        if (sign === "<") return steps.some(s => is(String.raw`${name}\s*(?:\+\+|(?:[+*]|<<)=\s*${number})|\+\+${name}`, s));
        return !!name && steps.some(s => is(String.raw`${name}\s*(?:--|(?:[-/]|>>)=\s*${number})|--${name}`, s)) && first.split(",").some(s => is(String.raw`(?:(?:unsigned|int|size_t|uint\d+_t)\s+)?${name}\s*=\s*${number}`, s));
    });
}

/** The loops without a mark in C code, except for those with a constant number of passes: [{ line, name, head }]. `macros` have marks. */
export function unmarkedIn(source, macros) {
    const text = plain(source), found = [], marked = at => macros.has(text.slice(at, at + 200).match(/^[\s\\]*(\w+)/)?.[1]);
    // The name of the function, or of the macro
    const starts = [...text.matchAll(/^(?![A-Z_]+\()(\w+)\(|^#define\s+(\w+)/gm)], ends = new Set();
    const add = (at, head) => found.push({ line: text.slice(0, at).split("\n").length, name: starts.findLast(m => m.index <= at)?.slice(1).find(Boolean) ?? "", head: head.replace(/[\s\\]+/g, " ").trim() });
    for (const { index: at } of text.matchAll(/\bdo\b/g)) {
        // The other end of it: the first `while` behind it at the same depth
        let depth = 0, i = at + 2;
        for (; i < text.length; i++) {
            depth += (text[i] === "{") - (text[i] === "}");
            if (!depth && /^\bwhile\b/.test(text.slice(i, i + 6)) && /\W/.test(text[i - 1])) {
                const end = behindBrackets(text, i);
                // for (...) or while (...) inside of a do without braces have a body.
                if (/^\s*(;|\\?\s*$|\))/m.test(text.slice(end))) break;
            }
        }
        ends.add(i);
        const head = text.slice(i, behindBrackets(text, i));
        if (!marked(at + 2) && !/^while\s*\(0\)$/.test(head)) add(at, "do " + head);
    }
    for (const { index: at } of text.matchAll(/\b(for|while)\s*\(/g)) {
        if (ends.has(at)) continue;
        const end = behindBrackets(text, at), head = text.slice(at, end);
        if (!marked(end) && !isShort(head)) add(at, head);
    }
    return found.sort((a, b) => a.line - b.line);
}

/** Macros whose text has a mark, also by another macro */
export function markingMacros(sources) {
    const texts = sources.flatMap(source => [...plain(source).matchAll(/^#define\s+(\w+)((?:[^\n]*\\\n)*[^\n]*)/gm)]), all = new Set(["LOOP", "COUNTS"]);
    for (let size = 0; size !== all.size;) {
        size = all.size;
        for (const [, name, text] of texts) if ([...text.matchAll(/\w+/g)].some(([word]) => all.has(word))) all.add(name);
    }
    return all;
}

export function loopsWithoutMark(read = file => readFileSync(join(root, file), "utf8")) {
    const files = filesOfModule(read), macros = markingMacros(files.map(read));
    return files.flatMap(file => unmarkedIn(read(file), macros).map(loop => ({ file, ...loop })));
}

/** C code without what only the proofs, the tests of what a function says, and the sanitizer compile */
function compiled(text) {
    const open = [];
    return text.split("\n").map(line => {
        const [, word, rest] = line.match(/^\s*#\s*(ifdef|ifndef|if|else|elif|endif)\b(.*)/) ?? [];
        // 1 for code that only they see, -1 for what they don't see
        const only = /\b(CBMC|\w+_SAYS|address_sanitizer)\b/.test(rest) ? word === "ifndef" || /!\s*defined/.test(rest) ? -1 : 1 : 0;
        if (word?.startsWith("if")) open.push(only);
        if (word === "else" || word === "elif") open.push(-open.pop());
        if (word === "endif") open.pop();
        return word || open.includes(1) ? "" : line;
    }).join("\n");
}

// Clearing or copying so many bytes always takes the same time: sizes, names for numbers, and what planned.h makes of them
const always = /^(?:sizeof\s*(?:\((?:[^()]|\([^()]*\))*\)|\w+)|offsetof\s*\([^()]*\)|\bplanned_\w+|\b\d\w*|\b[A-Z][A-Z0-9_]*\b|[-+*/(), ]|<<)*$/;

/** The names that passes.txt needs for a file, without the numbers of loops: "file function" for loops with a mark, and "file function copy" for
 *  what clears or copies bytes. The compiler can know that some of these are always short, so one that isn't in the table can still be fine. */
export function markedIn(file, source, macros) {
    const text = compiled(plain(source)).replace(/^#define(?:[^\n]*\\\n)*[^\n]*/gm, empty), starts = [...text.matchAll(/^(?![A-Z_]+\()(\w+)\(/gm)], names = new Set();
    for (const { 1: word, index: at } of text.matchAll(/\b(for|while|do|memcpy|memmove|memset|memcmp|calloc|try_calloc)\b/g)) {
        const place = starts.findLast(m => m.index <= at)?.[1], name = `${file} ${place}`, open = at + word.length;
        if (!place) continue;
        if (word === "do") {
            if (macros.has(text.slice(open).match(/^\s*(\w+)/)?.[1])) names.add(name);
            continue;
        }
        if (!/^\s*\(/.test(text.slice(open, open + 9))) continue;
        const end = behindBrackets(text, open);
        if (word === "for" || word === "while") {
            if (macros.has(text.slice(end, end + 200).match(/^\s*(\w+)/)?.[1])) names.add(name);
            continue;
        }
        // The last argument is the number of bytes. calloc() has two for it.
        let from = open, depth = 0;
        for (let i = open; i < end; i++) {
            if (text[i] === "(" && !depth++) from = i + 1;
            if (text[i] === ")") depth--;
            if (text[i] === "," && depth === 1 && !word.endsWith("calloc")) from = i + 1;
        }
        if (!always.test(text.slice(from, end - 1).trim())) names.add(name + " copy");
    }
    return names;
}

/** The same for all files that passes.mjs looks at. An SVG file pays for its work, see svg/work.h. */
export function loopsWithMark(read = file => readFileSync(join(root, file), "utf8")) {
    const files = filesOfModule(read), macros = markingMacros(files.map(read));
    return files.filter(file => !/^(svg|proofs)\//.test(file)).flatMap(file => [...markedIn(file, read(file), macros)]);
}
