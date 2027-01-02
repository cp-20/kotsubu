// parts.mjs: make the modules of the package for all formats but AVIF and HEIC: core.wasm, and one for each format that it
// reads or writes. An app only contains those that it imports. compact.sh makes one module of the same C code, for the Go
// package and for tests.
//
// They work together like one module:
// - All of them use the memory, the stack and the allocator of core.wasm, so nobody copies a picture to pass it on.
// - core.wasm has an array for the data of the parts. This script gives each one its place there. Code that finds its data at
//   any place (-fPIC) would be larger and slower.
// - A part calls core.wasm directly, a few times for each row of a picture. The calls in the other direction go through
//   JavaScript, which makes the instance of the part at the first one, a few times for each picture. See src/engine/links.mjs.
// - wasm-ld only imports the stack pointer into code made with -fPIC. So we change that in the text form of the parts.
//
// Environment: BUILD_DIR and OUT_DIR. With NAMES=1, the modules keep the names of their functions, for profiles.
import { strict as assert } from "node:assert";
import { execFile } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { delimiter, dirname, join } from "node:path";
import { promisify } from "node:util";
import { checkBorrowed } from "./borrowed.mjs";

const here = import.meta.dirname, build = process.env.BUILD_DIR ?? join(here, "build"), out = process.env.OUT_DIR ?? join(here, "dist"), work = join(build, "parts");

const words = text => text.trim().split(/\s+/);

// Files can be in several parts. Those without a format of their own, such as the checksums, are in the core.
const core = `alpha-mask areas bmp checksums codecs exif format-choice grow lanczos marks memory output planes profile resize shrink strips unseen webp-file
    complete/codec`;
const parts = {
    "read-jpeg": "jpeg-data jpeg-reader jpeg-wide",
    "read-png": "apng png-chunks png-reader zlib-reader",
    "read-gif": "gif gif-planes gif-reader",
    "read-webp": "alpha-reader vp8/decoder vp8/pixels vp8l-codes vp8l-colors vp8l-picture vp8l-predict vp8l-reader vp8l-symbols webp-animation webp-file webp-reader",
    // JPEG and WebP data in a TIFF file need the readers for them, too.
    "read-tiff": "tiff-fax tiff-jpeg tiff-log tiff-lzw tiff-pixels tiff-reader tiff-rows tiff-samples tiff-tags webp-file zlib-reader",
    "read-svg": `png-chunks svg/cover svg/document svg/draw svg/effects svg/filter svg/ink svg/marker svg/outline svg/paint svg/path svg/picture
        svg/sheet svg/style svg/svg svg/text svg/values`,
    "write-webp": "look vp8/encoder vp8l vp8l-any vp8l-writer webp webp-choice webp-file webp-near",
    // Who only reads JPEG files never writes them again with fewer bytes.
    "write-jpeg": "jpeg-look jpeg-repack jpeg-writer look",
    // An animated PNG file also needs the writer for WebP, which finds out what changes between the frames.
    "write-png": "deflate deflate-blocks deflate-parts deflate-paths png-writer",
};
/** sequence.mjs calls these. All others that JavaScript needs are in the core. */
const forJavaScript = { "read-gif": ["gif_open", "gif_next", "gif_close", "gif_arrives", "gif_room", "gif_arrived", "gif_finish", "gif_turns", "gif_arrival_free"] };
// Most of the work for an SVG file is in the other files.
const rare = new Set(["draw", "filter", "ink", "marker", "picture", "sheet", "style", "svg", "text"].map(name => "svg/" + name));

/**
 * V8 unrolls loops and inlines functions by itself, and we write SIMD instructions by hand. If LLVM does all of that, too, the
 * modules are a tenth larger, and conversions save less than 1 % of their instructions. So only these functions are optimized for
 * speed alone, and those with a WIDE_LOOP. Most of them take 0.1 % of the time or more on average, or 5 % for some kind of picture.
 * Functions whose names come from a macro also stay as they are.
 * `sharpen`, `count_branches` and `make_table` aren't here: they would make write-webp.wasm 16 KB larger, and save 0.01 ms.
 *
 * Measure in workerd, with bench/instructions.mjs. It checks each access to the memory, so a call or a loop that LLVM left as it
 * was costs more there than in Node.js.
 */
const fast = new Set(words(`add_any_columns add_chunk add_length add_letters add_line add_lines add_one_row add_picture add_route add_rows_chunk
    add_some_rows add_symbol adler_of areas_weight best_filter cheapest_way choose_lengths choose_steps clear_rows code_bits
    code_cheapest_split code_chroma code_large code_lengths code_partitions code_split code_strip compare_modes compare_pixels compare_rows
    convert_row copy_around copy_changed copy_clear copy_indices copy_opaque copy_repeats copy_words cost_of_large costs_for
    count_bytes count_fresh count_items count_means count_tokens cover_line cover_outline cover_shape curve_range cuts_groups
    distance_code draw_colors draw_edge draw_marked draw_row empty_queue encode_still end_block expand few_steps fill_changes
    fill_costs fill_means fill_rows filter_gradient find_codes find_colors find_groups find_indices find_matches find_name
    find_options find_part find_repeated find_seen_groups find_some_copies find_squares find_tints fine_row finish_clear
    finish_opaque finish_row first_changes first_groups gif_read gif_row guess_modes guessed_code import_colors import_large import_plain
    import_planes import_rows inverse_1 inverse_2 inverse_row join_indices join_marks join_parts kernel_values lane_event
    lanes_clear lanes_fetch lanes_full lanes_next large_blocks large_edges large_errors last_join less_green_all level_tables
    look_at lossy_add lossy_open lzw_batches lzw_codes_alone make_header make_lengths make_levels make_lossless make_room
    make_samples make_straight make_token_codes make_twos mark_update mask_write narrow_steps new_writer
    next_group next_total open_drawing order_codes output_room output_space pack_if_opaque pack_opaque packed_clear_strip
    packed_strip paint palette_count part_of_row parts_alike place_bits place_row plane_rows planes_update prepare_frame
    put_on_white put_row put_smoothed put_tokens read_few read_first_tokens read_indices read_items read_modes read_number
    read_png read_quickly read_scan_data read_tokens reduce_far_columns repeats repeats_compare resize_rows row_indices
    row_levels row_work rows_below scan_row second_forward second_transform sequential_row set_costs sharp_rows
    shrink_update simplify_colors size_of skip_codes skip_table slots_to_row sort_colors sort_symbols sort_uses still_frame
    sum_clear sum_opaque sum_rows sum_tints sum_words survey_rows take_name take_webp transform_large trimmed try_colors
    uneven_edges uneven_seen unseen_marks unseen_row use_code vp8_more vp8l_rows walk_curve webp_next weigh_samples
    wide_clear_strip wide_steps wide_strip write_block write_byte_code write_colors write_drawing write_index_head
    write_indices write_item_codes write_items write_lengths write_pairs write_partition write_probabilities write_token_code
    write_values write_words`));
const mode = ["-O3", "-flto", "-DNDEBUG", "-DWIDE_LOOPS", "-fno-vectorize", "-fno-slp-vectorize", "-msimd128", "-mrelaxed-simd", "-Werror=macro-redefined"];
// The data and the stack take 1.1 MB of the memory. Pictures up to about 320 x 240 need less than the rest, so it doesn't have to grow for them.
const STACK = 512 << 10, MEMORY = 49 << 16, LIMIT = 64 << 20;
// Binaryen would undo noinline for functions with a single caller. See simd.h.
const inline = "--one-caller-inline-max-function-size=30";

const run = promisify(execFile), emscripten = dirname(realpathSync((process.env.PATH ?? "").split(delimiter).map(d => join(d, "emcc")).find(existsSync) ?? "emcc"));
const tool = name => join(emscripten, "../bin", name);
/** Do `job` for all of them, on as many CPUs as this process may use */
async function each(list, job) {
    const left = [...list];
    await Promise.all(Array.from({ length: availableParallelism() }, async () => { while (left.length) await job(left.shift()); }));
}
const object = name => join(work, name.replace("/", "-") + ".o");
const emcc = (...options) => run("emcc", options.flat(), { env: { ...process.env, EMCC_CORES: "1", BINARYEN_CORES: "1" }, maxBuffer: 1 << 26 });

rmSync(work, { recursive: true, force: true });
mkdirSync(join(build, "font"), { recursive: true });
mkdirSync(work, { recursive: true });
mkdirSync(out, { recursive: true });
await run("node", [join(here, "svg/font.mjs"), join(build, "src/Abel-Regular.ttf"), join(build, "src/Abel-OFL.txt"), join(build, "font/font.h")]);
copyFileSync(join(emscripten, "system/lib/emmalloc.c"), join(work, "emmalloc.c"));
await run("patch", ["-s", "-f", "-F", "0", join(work, "emmalloc.c"), join(here, "emmalloc-grow.patch")]);

/* ---- Compile ---- */

const objects = Object.fromEntries(Object.entries({ core, ...parts }).map(([name, files]) => [name, words(files).map(object)]));
const sources = new Set([core, ...Object.values(parts)].flatMap(words)), folders = ["", "complete", "svg", "vp8"].map(name => join(here, name)), attributes = join(work, "attributes.csv");
const defined = new Set(), wide = new Set();
for (const folder of folders) for (const file of readdirSync(folder).filter(file => /\.[ch]$/.test(file))) {
    // The style of our code tells the names: a definition has its name at the start of a line.
    let name;
    for (const [, begin, loop] of readFileSync(join(folder, file), "utf8").matchAll(/^(?:([a-z]\w*)\(|\s+(WIDE_LOOP)$)/gm)) loop ? wide.add(name) : defined.add(name = begin);
}
for (const name of fast) assert(defined.has(name), `There is no ${name} any more. Which function has its work now?`);
// In a function with optsize, LLVM makes no SIMD instructions, and it would put a small function with a WIDE_LOOP into such a one.
writeFileSync(attributes, [...defined].map(name => wide.has(name) ? name + ",noinline\n" : fast.has(name) ? "" : name + ",optsize\n").join(""));
await each(sources, file =>
    emcc(mode, "-mllvm", "-forceattrs-csv-path=" + attributes, rare.has(file) ? "-Oz" : [], "-I" + join(build, "font"), "-c", join(here, file + ".c"), "-o", object(file)));
// Without -flto, as in compact.sh: LLVM knows what malloc() does, and would change our own.
for (const file of [join(work, "emmalloc.c"), join(emscripten, "system/lib/libc/sbrk.c")]) {
    objects.core.push(join(work, file.match(/(\w+)\.c$/)[1] + ".o"));
    await emcc("-O3", "-DNDEBUG", "-fno-builtin", "-c", file, "-o", objects.core.at(-1));
}

/* ---- Link ---- */

/** The names that some objects define, and those that they need from elsewhere */
async function symbols(files) {
    const list = async option => (await run(tool("llvm-nm"), ["--format=posix", "--extern-only", option, ...files], { maxBuffer: 1 << 26 })).stdout.split("\n").map(line => line.split(" ")[0]).filter(name => name && !name.endsWith(":"));
    const defined = new Set(await list("--defined-only"));
    return { defined, needed: (await list("--undefined-only")).filter(name => !defined.has(name)) };
}
const names = Object.keys(objects), known = Object.fromEntries(await Promise.all(names.map(async name => [name, await symbols(objects[name])])));
/** What a module exports for the others. The aligned_alloc() of the library for C, which each part has, calls posix_memalign(). */
const exportsOf = name => [...new Set(names.filter(n => n !== name).flatMap(n => known[n].needed).filter(n => known[name].defined.has(n)))].concat(name === "core" ? ["posix_memalign", "realloc", "memalign"] : []);

/** Link a module, and return its text form. */
async function link(name, ...options) {
    const file = join(work, name + ".wasm");
    const { stderr } = await emcc(mode, objects[name], options, "--no-entry", "--profiling-funcs", "-Wl,-mllvm,-vectorize-loops=false,-mllvm,-vectorize-slp=false", "-Wl,--import-undefined", exportsOf(name).map(n => "-Wl,--export=" + n), "-Wl,--export=__heap_base,--export=__stack_pointer",
        "-sBINARYEN_EXTRA_PASSES=" + inline, "-sMALLOC=none", "-sSTANDALONE_WASM", "-sFILESYSTEM=0", "-sABORTING_MALLOC=0", "-sALLOW_MEMORY_GROWTH=1", "-sINITIAL_MEMORY=" + MEMORY, "-sMAXIMUM_MEMORY=" + LIMIT,
        "-sERROR_ON_UNDEFINED_SYMBOLS=0", "-sWARN_ON_UNDEFINED_SYMBOLS=0", "-o", file);
    assert(!/not vectorized/.test(stderr), "LLVM cannot make SIMD instructions of a WIDE_LOOP:\n" + stderr);
    await run(tool("wasm-dis"), [file, "-o", join(work, name + ".wat")]);
    return readFileSync(join(work, name + ".wat"), "utf8");
}
/** The value of a global that a module exports */
function addressOf(text, name) {
    const global = text.match(new RegExp(`\\(export "${name}" \\(global (\\S+?)\\)\\)`))[1];
    return Number(text.split("\n").find(line => line.startsWith(` (global ${global} `)).match(/i32\.const (\d+)/)[1]);
}
const room = join(work, "room"), next = address => Math.ceil(address / 64) * 64;
/** The core with an array of that many bytes for the data of the parts */
async function linkCore(bytes) {
    writeFileSync(room + ".c", `char parts[${bytes}] __attribute__((aligned(64), used));\n`);
    await emcc(mode, "-c", room + ".c", "-o", room + ".o");
    return link("core", room + ".o", "-sSTACK_SIZE=" + STACK, "-Wl,--wrap=emscripten_resize_heap,--export=parts");
}
// Its data comes first, so the array begins at the same place, whatever its size is.
const texts = {}, start = addressOf(await linkCore(MEMORY / 2), "parts");
let end = start;
for (const name of Object.keys(parts)) {
    // The stack of a part is never used.
    texts[name] = await link(name, "-sIMPORTED_MEMORY=1", "-sGLOBAL_BASE=" + end, "-sSTACK_SIZE=16");
    end = next(addressOf(texts[name], "__heap_base"));
}
texts.core = await linkCore(end - start);
assert.equal(addressOf(texts.core, "parts"), start);
assert(addressOf(texts.core, "__heap_base") >= end);

/* ---- Let them share the stack ---- */

const without = (text, name) => text.replace(new RegExp(`\\n \\(export "${name}" .*`), "");
/** Replace something that has to be there exactly once. */
function swap(text, from, to) {
    assert.equal(text.split(from).length, 2, `${from} should be there once`);
    return text.replace(from, () => to);
}
function share(name, text) {
    // workerd checks each access, and twice if the address could be behind the smallest memory. So say how large it really is.
    assert.equal(Number(text.match(/\(import "\w+" "memory" \(memory \S+ (\d+)/)[1]) << 16, MEMORY);
    const pointer = text.match(/\(export "__stack_pointer" \(global (\S+)\)\)/)[1];
    text = swap(text, text.split("\n").find(line => line.startsWith(` (global ${pointer} `)) + "\n", "");
    text = text.replace("\n (import ", () => `\n (import "env" "__stack_pointer" (global ${pointer} (mut i32)))\n (import `);
    // The core has the only table for function pointers. The one of a part has nothing but this function, which does nothing.
    assert(!text.includes("(call_indirect"), "A part calls a function through a pointer");
    assert.match(text, /\n \(elem \S+ \(i32\.const \d+\) \$__wasm_call_ctors\)\n/, "A part has function pointers");
    text = text.replace(/\n \(elem .*/, "").replace(/\n \(table .*/, "");
    const wanted = new Set([...exportsOf(name), ...forJavaScript[name] ?? []]);
    return text.replace(/\n \(export "(.*?)" .*/g, (line, name) => wanted.has(name) ? line : "");
}
const features = "simd relaxed-simd bulk-memory bulk-memory-opt mutable-globals sign-ext nontrapping-float-to-int multivalue reference-types".split(" ").map(f => "--enable-" + f);
await each(names, async name => {
    const text = name === "core" ? ["parts", "__heap_base"].reduce(without, texts.core) : share(name, texts[name]);
    const from = join(work, name + ".shared.wat"), to = join(out, name + ".wasm");
    writeFileSync(from, text);
    await run("node", [join(here, "test/relaxed.mjs"), from]);
    await run(tool("wasm-opt"), [...features, from, "-O3", inline, "--symbolmap=" + to + ".symbols", process.env.NAMES ? "-g" : "--strip-debug", "--strip-producers", "--strip-target-features", "-o", to]);
});

/* ---- Check that every import has a match ---- */

const modules = Object.fromEntries(names.map(name => [name, new WebAssembly.Module(readFileSync(join(out, name + ".wasm")))])), offers = new Map();
for (const [name, module] of Object.entries(modules)) for (const e of WebAssembly.Module.exports(module)) {
    assert(!offers.has(e.name), `${name} and ${offers.get(e.name)?.from} both export ${e.name}`);
    offers.set(e.name, { from: name, kind: e.kind });
}
for (const [name, module] of Object.entries(modules)) for (const { name: wanted, kind } of WebAssembly.Module.imports(module))
    assert(offers.get(wanted)?.kind === kind && offers.get(wanted).from !== name, `nobody has ${wanted} for ${name}`);
// And no part needs another one that an app may not have.
checkBorrowed(modules);
for (const name of names) console.log(name.padEnd(12), String(readFileSync(join(out, name + ".wasm")).length).padStart(8), "bytes");
console.log(`The data of the parts takes ${end - start} bytes.`);
