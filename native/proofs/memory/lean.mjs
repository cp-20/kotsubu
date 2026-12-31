// Writes the programs that follow a reader (vp8.h, gif.h, lzw.h) as definitions in Lean, so that Lean can prove that they are the programs
// of the definitions in ../Spec.
//     node native/proofs/memory/lean.mjs [--write] [NAME...]    only these files, such as BmpFollowed. Without --write, they have to be up to date.
//
// CBMC reads the C code, so both see the same types, conversions and macros. This file only prints its tree:
// - An unsigned number is a Nat, and every sum, difference, product and shift to the left is modulo a power of two.
// - A signed number is an Int without any limit. The proofs of the same functions show that none of them overflows.
// - All variables that the functions change are fields of `State`. Those of anything() are in `Any`.
// - A function gets a state and returns the next one, or a value if it changes nothing.
// - A pointer to a structure stands for what is in it. A function that writes there changes nothing else, and returns the new
//   structure. No other function calls it.
// - A pointer to numbers is a function that gives the one at each place. Its address as a number is another one of `Any`.
// - An array that the functions change is such a function, too. With memberArrays, so are
//   arrays in structures. A structure with a function needn't have decidable equality.
// - PRODUCT() is a multiplication, as in the proof of product() in ../../lines.h.
// Some functions of the readers and writers themselves are here, too, as the compiler sees them (`whole`):
// - Each one has a `State` of its own with its parameters and variables, in a namespace. A variable without a value is `unknown`.
// - A loop repeats its step up to `fuel` times (Loop.lean). The proofs of the same functions show that each loop ends, so what
//   is true for all numbers from some one on is true for the C code.
// - Parameters that point to numbers are different arrays. A call with the same one twice stops it.
// - Other pointers are places (Pointers.lean): in an array that the function doesn't change, or in `memory` if they are in a structure.
//   `memory` has bytes. A pointer to something else can't be one to them, and no variable points to a structure.
// - No number of a place is negative: CBMC proves this for functions with a promise. For others, `kindOfParameter` looks for it.
// - A return or a break in a loop sets `returned` or `brokenN`, and then the loop has no next step.
// - Functions that are `given` have no text here. `Given` has one for each of them, and gets all that it looks at and the number of the call. A theorem says
//   what they do, as their promises in C. A structure with pointers to other ones has a number for all `behind` them.
// Assertions are left out: CBMC proves them. An operation that isn't in this file stops it.
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";

const here = import.meta.dirname, native = resolve(here, "../..");
const { values: options, positionals: names } = parseArgs({ allowPositionals: true, options: { write: { type: "boolean" } } });

// Several C files can have the same header, and need other functions of it.
const programs = [
    { source: "vp8/modes.c", target: "Vp8ModeFollowed.lean", space: "Kotsubu.Spec.Vp8.ModeFollowed", what: "vp8-modes.h", memberArrays: true,
        functions: /^vp8_(small_answer|small_chance|square_above|square_left|says_square|says_modes|mode_chance|mode_answer|begin_modes|resume_modes|says_mode_row_end|says_row_start|says_column|says_column_end)$/ },
    { source: "vp8/modes.c", target: "Vp8HeaderFollowed.lean", space: "Kotsubu.Spec.Vp8.HeaderFollowed", what: "vp8-header.h", memberArrays: true,
        functions: /^vp8_(first_part|begin_file|(segment|filter)_(bits|signed|answer)|says_(segments|smoothing|changes|chances|context_end)|filter_level|outer|inner|interior|rough|quant_(base|answer|step)|(update|usual)_chance|(change|parts?)_answer)$/ },
    { source: "vp8/levels.c", target: "Vp8Followed.lean", space: "Kotsubu.Spec.Vp8.Followed", what: "vp8.h", functions: /^vp8_says(_(chance|begin|level|range|size|blocks|block|block_end|sides|macroblock|macroblock_end))?$/ },
    { source: "vp8/samples.c", target: "Vp8SidesFollowed.lean", space: "Kotsubu.Spec.Vp8.SidesFollowed", what: "vp8-samples.h", functions: /^vp8_says_(picture|around_(row|next|end))$/ },
    { source: "proofs/memory/vp8-placement.h", knows: "VP8_LAYOUT_WORDS", uses: "all", target: "Vp8PlacementFollowed.lean",
        space: "Kotsubu.Spec.Vp8.PlacementFollowed", what: "vp8-placement.h", functions: /^vp8_says_(room|offsets)$/ },
    { source: "gif-reader.c gif.c", target: "GifFollowed.lean", space: "Kotsubu.Spec.GifPlaces.Followed", what: "gif.h and gif-canvas.h", functions: /^(gif_says_(start|block|more|last|drawn|counts)|walk_(file|begin|scan_block|block|part|end|end_image|end_extension|scan|plays|has)|seen_(begin|index|image))$/ },
    { source: "gif.c", target: "FramesFollowed.lean", space: "Kotsubu.Spec.Frames.Followed", what: "../../frame-sum.h", functions: /^count_frame$/ },
    { source: "proofs/memory/strip-place.h", knows: "STRIP_COORDINATES", uses: "all", target: "StripFollowed.lean",
        space: "Kotsubu.Spec.Strip.Followed", what: "strip-place.h", functions: /^strip_/ },
    { source: "resize.c areas.c lanczos.c", whole: true, uses: "all", target: "AreasFollowed.lean", space: "Kotsubu.Spec.Areas.Followed",
        what: "the code for areas_axis, common_divisor and next_total", functions: /^(areas_axis|next_total)$/ },
    { source: "gif-reader.c", target: "LzwFollowed.lean", space: "Kotsubu.Spec.Places.Followed", what: "lzw.h", functions: /^lzw_says(_(begin|color|block|end|gone|code))?$/ },
    { source: "proofs/memory/png-says.h", uses: "all", target: "PngFollowed.lean", space: "Kotsubu.Spec.Png.Followed", what: "png-says.h", functions: /^png_says_/ },
    { source: "proofs/memory/png-info.h", uses: "all", target: "PngInfoFollowed.lean", space: "Kotsubu.Spec.Png.InfoFollowed", what: "png-info.h", functions: /^png_info_/ },
    { source: "exif.c", target: "ExifFollowed.lean", space: "Kotsubu.Spec.ExifFollowed", what: "exif-says.h", functions: /^exif_says_/ },
    { source: "proofs/memory/png-row.h", uses: "all", target: "PngRowFollowed.lean", space: "Kotsubu.Spec.Png.RowFollowed", what: "png-row.h", functions: /^png_row_/ },
    { source: "vp8l-codes.h", knows: "KNOWS_CODES", uses: ["says_begin", "says_number"], target: "Vp8lFollowed.lean", space: "Kotsubu.Spec.Vp8l.Followed", what: "vp8l-lengths.h", functions: /^says_(length|start|begin|number)$/ },
    { source: "proofs/memory/jpeg-before.h", uses: "all", target: "JpegBeforeFollowed.lean", space: "Kotsubu.Spec.Jpeg.BeforeFollowed", what: "jpeg-before.h", functions: /^jpeg_before_(byte|resume)$/ },
    { source: "proofs/memory/jpeg-corrections.h", knows: "KNOWS_CORRECTIONS", uses: "all", target: "JpegAcFollowed.lean", space: "Kotsubu.Spec.Jpeg.AcFollowed", what: "jpeg-corrections.h", functions: /^jpeg_(correct|begin|band)$/ },
    { source: "proofs/memory/jpeg-progress.h", knows: "KNOWS_DC", uses: "all", target: "JpegDcFollowed.lean", space: "Kotsubu.Spec.Jpeg.DcFollowed", what: "jpeg-progress.h", functions: /^jpeg_dc_change$/ },
    { source: "proofs/memory/jpeg-scan.h", knows: "SCAN_SAYS", uses: ["jpeg_says_scan", "jpeg_says_run", "jpeg_says_end", "jpeg_says_segment"], target: "JpegScanFollowed.lean", space: "Kotsubu.Spec.Jpeg.ScanFollowed", what: "jpeg-scan.h", functions: /^jpeg_says_(scan|run|end|segment)$/ },
    { source: "proofs/memory/jpeg-waves.h", knows: "KNOWS_WAVES", uses: ["jpeg_says_level", "jpeg_says_place"], target: "JpegWavesFollowed.lean", space: "Kotsubu.Spec.Jpeg.WavesFollowed", what: "jpeg-waves.h", functions: /^jpeg_says_(level|place)$/ },
    { source: "proofs/memory/jpeg-walk.h", knows: "KNOWS_WALK", uses: ["jpeg_says_first", "jpeg_says_next", "jpeg_says_row_end", "jpeg_says_restart"], target: "JpegWalkFollowed.lean", space: "Kotsubu.Spec.Jpeg.WalkFollowed", what: "jpeg-walk.h", memberArrays: true, functions: /^jpeg_says_(first|next|row_end|restart)$/ },
    { source: "proofs/memory/jpeg-tables.h", uses: "all", target: "JpegTablesFollowed.lean", space: "Kotsubu.Spec.Jpeg.TablesFollowed", what: "jpeg-tables.h", functions: /^jpeg_says_(file|tables?|frame|component|again|segment_codes|codes|typical|typical_byte|same_codes)$/ },
    { source: "proofs/memory/webp-alone.h", knows: "WEBP_ALONE_CHECK", uses: "all", target: "WebpAloneFollowed.lean",
        space: "Kotsubu.Spec.Webp.AloneFollowed", what: "webp-alone.h", functions: /^webp_alone_/ },
    { source: "webp-file.c", target: "WebpFollowed.lean", space: "Kotsubu.Spec.Webp.Followed", what: "webp-walk.h", functions: /^webp_says_/ },
    { source: "proofs/memory/webp-written.h", knows: "KNOWS_WRITTEN", uses: ["webp_writes_canvas", "webp_writes_profile", "webp_writes_plays", "webp_writes_frame"], target: "WebpWrittenFollowed.lean", space: "Kotsubu.Spec.Webp.WrittenFollowed", what: "webp-written.h", functions: /^webp_writes_/ },
    { source: "proofs/memory/webp-cost.h", knows: "WEBP_COUNT_SIZES", uses: "all", target: "WebpCostFollowed.lean", space: "Kotsubu.Spec.Webp.CostFollowed", what: "webp-cost.h", functions: /^webp_cost_/ },
    { source: "apng.c", target: "ApngFollowed.lean", space: "Kotsubu.Spec.Png.FramesFollowed", what: "apng-walk.h", functions: /^apng_says_/ },
    { source: "proofs/memory/apng-accepted.h", knows: "APNG_CHECK_FRAME", uses: "all", target: "ApngAcceptedFollowed.lean",
        space: "Kotsubu.Spec.Png.AcceptedFollowed", what: "apng-accepted.h", functions: /^apng_accept_/ },
    { source: "proofs/memory/apng-copy.h", knows: "APNG_CHECK_COPY", uses: "all", target: "ApngCopyFollowed.lean",
        space: "Kotsubu.Spec.Png.CopyFollowed", what: "apng-copy.h", functions: /^apng_copy_/ },
    { source: "proofs/memory/webp-accepted.h", knows: "WEBP_CHECK_HEADERS", uses: "all", target: "WebpAcceptedFollowed.lean",
        space: "Kotsubu.Spec.Webp.AcceptedFollowed", what: "webp-accepted.h", functions: /^webp_accept_/ },
    { source: "proofs/memory/vp8l-steps.h", uses: "all", target: "Vp8lStepsFollowed.lean", space: "Kotsubu.Spec.Vp8l.StepsFollowed", what: "vp8l-steps.h", functions: /^steps_/ },
    { source: "proofs/memory/vp8l-tiles.h", uses: "all", target: "Vp8lTallyFollowed.lean", space: "Kotsubu.Spec.Vp8l.TallyFollowed", what: "vp8l-tiles.h", functions: /^tile_/ },
    { source: "vp8l.c vp8l-writer.c vp8l-any.c", whole: true, given: ["output_write", "output_space", "output_used"], target: "WriterFollowed.lean", space: "Kotsubu.Spec.Writer.Followed", what: "native/vp8l.c, native/vp8l-writer.c and native/vp8l-any.c",
        recordArrays: ["Tile"], functions: /^(write_group_image|make_lengths|vp8l_(plan|write)_plain|count_items|write_item_codes|write_token_head|write_tokens|write_index_(head|start)|write_last_items)$/ },
    { source: "vp8l-any.c", knows: "GROUPS_SAYS", uses: ["items_say_count", "items_say_number"], target: "WriterItemsFollowed.lean", space: "Kotsubu.Spec.Writer.ItemsFollowed", what: "vp8l-items.h", functions: /^items_say_(count|number)$/ },
    { source: "proofs/memory/jpeg-band.h", knows: "KNOWS_BAND", uses: "all", target: "JpegBandFollowed.lean", space: "Kotsubu.Spec.Jpeg.BandFollowed", what: "jpeg-band.h", functions: /^jpeg_band_(skip|left|wave)$/ },
    { source: "tiff-fax.c", knows: "FAX_WORDS_READ", uses: ["fax_word", "fax_run", "fax_entry", "fax_prefix", "fax_action"],
        target: "FaxFollowed.lean", space: "Kotsubu.Spec.Fax.Followed", what: "fax-words.h", functions: /^fax_(word|run|entry|prefix|action)$/ },
    { source: "profile.c", knows: "PROFILE_TAGS", uses: ["profile_samples", "profile_tag", "profile_primary", "profile_curve", "profile_place", "profile_sum"],
        target: "ProfileFollowed.lean", space: "Kotsubu.Spec.Profile.Followed", what: "profile-tags.h", functions: /^profile_(samples|tag|primary|curve|place|sum)$/ },
    { source: "proofs/memory/jpeg-zero-runs.h", knows: "KNOWS_ZERO_RUNS", uses: "all", target: "JpegZeroFollowed.lean", space: "Kotsubu.Spec.Jpeg.ZeroFollowed", what: "jpeg-zero-runs.h", functions: /^jpeg_run_(passed|index|between|before|left)$/ },
    { source: "proofs/memory/jpeg-tokens.h", knows: "KNOWS_RARE_TOKENS", uses: "all", target: "JpegTokensFollowed.lean", space: "Kotsubu.Spec.Jpeg.TokensFollowed", what: "jpeg-tokens.h", functions: /^jpeg_token_(zeros|field|sign)$/ },
    { source: "proofs/memory/jpeg-last.h", knows: "KNOWS_LAST", uses: "all", target: "JpegLastFollowed.lean", space: "Kotsubu.Spec.Jpeg.LastFollowed", what: "jpeg-last.h", functions: /^jpeg_last_(number|length|shift|distance)$/ },
    { source: "proofs/memory/jpeg-kinds.h", knows: "KNOWS_KINDS", uses: "all", target: "JpegKindsFollowed.lean", space: "Kotsubu.Spec.Jpeg.KindsFollowed", what: "jpeg-kinds.h", functions: /^jpeg_kind_match$/ },
    { source: "bmp.c", target: "BmpFollowed.lean", space: "Kotsubu.Spec.Bmp.Followed", what: "bitmap.h", functions: /^bitmap_says_/ },
];

/** What CBMC prints. Most of it are the spaces in front of its lines, and with them it can be longer than any string. */
function parsed(output) {
    const decoder = new TextDecoder(), parts = [];
    for (let at = 0; at < output.length; at += 2 ** 24) parts.push(decoder.decode(output.subarray(at, at + 2 ** 24), { stream: true }).replace(/\n +/g, "\n"));
    return JSON.parse(parts.join("") + decoder.decode());
}

/** The table of symbols of a C file, as CBMC reads it. If that of a whole reader is too large for JSON.parse(), the source can be the header with
 *  the program. It needs the macro that shows it, if there is one, and the names of functions or "all", because CBMC only keeps what something `uses`. */
export function symbolsOf(source, { knows, uses, functions, whole }) {
    if (uses === "all") uses = [...readFileSync(resolve(native, source), "utf8").matchAll(/^(\w+)\(/gm)].map(m => m[1]).filter(name => functions.test(name));
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), out = join(folder, "program.i");
    try {
        const file = uses ? join(folder, "program.c") : resolve(native, source);
        if (uses) writeFileSync(file, `${knows ? `#define ${knows}\n` : ""}#include "contracts.h"\n#include "${source}"\nvoid uses(void) { ${uses.map(f => `(void) ${f};`).join(" ")} }\n`);
        // Our wasm_simd128.h provides the relaxed operations even when reading a whole implementation without CBMC contracts.
        const mode = whole ? "-D__wasm_relaxed_simd__" : "-DCBMC";
        execFileSync("goto-cc", ["-E", "-Werror", mode, "-DNDEBUG", "-DPRODUCTS", "-std=gnu11", "-include", join(here, "wasm32.h"), "-I", here, "-I", native, file, "-o", out]);
        return parsed(execFileSync("cbmc", ["--show-symbol-table", "--json-ui", out], { maxBuffer: Infinity })).find(x => x.symbolTable).symbolTable;
    } finally {
        rmSync(folder, { recursive: true });
    }
}

const statementOf = x => x.namedSub?.statement?.id, typeOf = x => x.namedSub.type, nameOf = x => x.namedSub.identifier.id, tagOf = type => type.id === "struct_tag" && nameOf(type);
const isCode = (x, statement) => x?.id === "code" && statementOf(x) === statement, isEffect = (x, statement) => x?.id === "side_effect" && statementOf(x) === statement;
const operations = { shl: (a, b) => a << b, lshr: (a, b) => a >> b, "+": (a, b) => a + b, "*": (a, b) => a * b, bitor: (a, b) => a | b, bitand: (a, b) => a & b, bitxor: (a, b) => a ^ b, bitnot: null };
const camel = name => name.replace(/_+(\w)/g, (_, c) => c.toUpperCase()).replace(/^(at|by|do|end|from|fun|have|if|in|let|match|opaque|open|section|show|then|variable|where|with)$/, "«$1»"), title = name => camel(name).replace(/^./, c => c.toUpperCase());
const indented = text => text.split("\n").map(l => "  " + l).join("\n");

/** The symbols of several files. A function with its code counts more than its declaration. Two files can have different static functions or
 *  variables of the same name: those of a later file get its name, too. No type can be another one there. */
export function joined(all, files = []) {
    const symbols = {}, hasValue = x => !x?.isType && ["code", "array", "struct", "constant"].includes(x?.value?.id), place = x => `${x.location.file}:${x.location.line}`;
    const membersOf = x => (x.type?.namedSub?.components?.sub ?? []).map(c => [c.namedSub.name.id, c.namedSub.type.id, c.namedSub.type.namedSub?.width?.id ?? c.namedSub.type.namedSub?.identifier?.id ?? ""].join(" ")).join("\n");
    all.forEach((some, i) => {
        const clash = Object.keys(some).filter(name => !name.includes("::") && hasValue(symbols[name]) && hasValue(some[name]) && place(symbols[name]) !== place(some[name]));
        const other = files[i]?.split("/").pop().replace(/\W/g, "_"), names = new Map(clash.map(name => [name, `${name}_in_${other}`]));
        const renamed = id => { const [first, ...rest] = id.split("::"); return names.has(first) ? [names.get(first), ...rest].join("::") : id; };
        const walk = x => {
            if (!x || typeof x !== "object") return;
            if (x.namedSub?.identifier && names.has(x.namedSub.identifier.id.split("::")[0])) x.namedSub.identifier.id = renamed(x.namedSub.identifier.id);
            if (x.namedSub?.["#identifier"]) x.namedSub["#identifier"].id = renamed(x.namedSub["#identifier"].id);
            Object.values(x).forEach(walk);
        };
        if (names.size) walk(some);
        for (const [name, x] of Object.entries(some)) {
            if (x.isType && symbols[name]?.isType && membersOf(x) && membersOf(symbols[name]) && membersOf(x) !== membersOf(symbols[name])) throw new Error(`two files have a different type ${name}`);
            const own = renamed(name);
            if (!(symbols[own]?.value?.id === "code" && x.value?.id !== "code")) symbols[own] = x;
        }
    });
    return symbols;
}

/** The name of the Lean file for a program, and its text */
export function translated(program) {
    const { source, target, space, what, functions, whole = false, given = [], memberArrays = whole } = program, symbols = program.symbols ?? joined(source.split(" ").map(s => symbolsOf(s, program)), source.split(" ").map(s => s.replace(/\.c$/, ""))), used = { State: new Map(), Any: new Map() }, tables = new Map(), constants = new Map(), records = new Map(), names = new Map(), done = new Map();
    const fail = (x, why) => { throw new Error(`${source}: ${why}: ${JSON.stringify(x).slice(0, 400)}`); };
    const follow = type => {
        while (/^(struct|union|c_enum)_tag$|^symbol_type$/.test(type.id)) type = symbols[nameOf(type)].type;
        return type;
    };
    const width = type => Number((type.namedSub.width ?? fail(type, "a type without a width")).id), isSigned = type => type.id === "signedbv" || type.id === "c_enum";

    /** The type in Lean. A structure has its name in C, or that of the first variable, parameter or member with it. */
    const leanType = (type, name) => {
        const t = follow(type), tag = tagOf(type);
        if (!name && names.has(tag)) return names.get(tag);
        if (isSigned(t)) return "Int";
        if (t.id === "unsignedbv") return "Nat";
        if (t.id === "bool" || t.id === "c_bool") return "Bool";
        if (t.id === "array") return `(Nat → ${leanType(t.sub[0], name)})`;
        if (whole && isMemory(t)) return "Pointer";
        if (t.id === "pointer") return leanType(t.sub[0], name);
        if (whole && isVector(t)) return "Four";
        if (whole && t.id === "empty") return "Nat"; // a byte
        if (t.id !== "struct") fail(t, "unknown type");
        const parts = members(t).map(([c]) => c);
        const own = type.namedSub["#typedef"]?.id ?? title(name), text = `structure ${own} where\n` + parts.map(c => `  ${camel(c.namedSub.name.id)} : ${leanType(typeOf(c), names.has(tagOf(typeOf(c))) ? undefined : c.namedSub.name.id)}`).join("\n") +
            (isDeep(t) ? "\n  behind : Nat" : "") + (memberArrays ? "\n  deriving Inhabited" : "\n  deriving Repr, DecidableEq, Inhabited");
        if (records.has(own) && records.get(own) !== text) fail(t, "two structures with the same name");
        records.set(own, text);
        if (tag && !names.has(tag)) names.set(tag, own);
        return own;
    };
    /** The members of a structure that are in Lean, with their numbers in C */
    const members = type => type.namedSub.components.sub.map((c, i) => [c, i]).filter(([c]) => {
        const kind = follow(typeOf(c)).id;
        return (kind !== "pointer" || whole && isMemory(typeOf(c))) && (memberArrays || kind !== "array") && c.namedSub.name.id[0] !== "$";
    });
    /** Whether a structure has a pointer to anything */
    const reaches = type => type.id === "array" ? reaches(follow(type.sub[0])) : ["struct", "union"].includes(type.id) ? type.namedSub.components.sub.some(c => reaches(follow(typeOf(c)))) : type.id === "pointer";
    /** Whether a structure has pointers to other structures */
    const isDeep = type => whole && type.namedSub.components.sub.some(c => follow(typeOf(c)).id === "pointer" && !isMemory(typeOf(c)));
    // Some read-only parameters point to a row of records. The promises
    // give the first element of the array, like a row of numbers.
    const recordArray = element => whole && element.id === "struct_tag" && isConstant(element) &&
        program.recordArrays?.includes(element.namedSub["#typedef"]?.id) && !reaches(follow(element));
    const isMemory = type => follow(type).id === "pointer" && (["signedbv", "unsignedbv", ...whole ? ["array", "empty"] : []].includes(follow(follow(type).sub[0]).id) || recordArray(follow(type).sub[0]));
    const isVector = type => type.id === "union" && type.namedSub.components.sub.map(c => c.namedSub.name.id).join("") === "bhwlfd";
    /** Whether something other than an assertion looks at this parameter */
    const looks = (x, name) => !!x && typeof x === "object" && !(isEffect(x, "function_call") && /^__CPROVER_(assert|assume)$/.test(x.sub[0].namedSub?.identifier?.id)) &&
        (x.id === "symbol" && nameOf(x) === name || (x.sub ?? []).some(y => looks(y, name)));

    let current = null; // the function with loops that this is about
    // A View has the numbers from when it was set. So nothing of what its function changes can be an array that one of its views shows.
    let views = new Map(), touched = new Set();
    let loops = { count: 0, texts: [] }; // Each condition and each step has a name, in the order of the C code. That makes proofs much shorter.
    const known = new Map(); // the names of parameters and local variables
    const kinds = new Map(); // of pointers and arrays among them: "array", "view", "pointer", or the number of an array in the memory
    let blocks = 0, scope = { memory: false, given: false, depth: 0, breaks: [] }; // what the current function uses, and the loops around this place
    const memory = () => { scope.memory = true; return current ? "s.memory" : "memory"; };
    const some = (x, is) => !!x && typeof x === "object" && (is(x) || (x.sub ?? []).some(y => some(y, is)));
    const uncast = x => { while (x.id === "typecast" && isPointed(x)) x = x.sub[0]; return x; };
    /** A pointer without its casts. They can hide what it points to (void, a vector), but not make other numbers of it. */
    const bare = x => {
        let inner = x;
        while (inner.id === "typecast" && follow(typeOf(inner)).id === "pointer") inner = inner.sub[0];
        if (inner !== x && !isNull(inner)) {
            const [to, from] = [x, inner].map(y => follow(typeOf(y)).id === "pointer" ? follow(follow(typeOf(y)).sub[0]) : fail(x, "a number as a pointer"));
            if (!(to.id === "empty" || isVector(to) || alike(to, from))) fail(x, "a cast to a pointer to something else");
        }
        return inner;
    };
    const alike = (a, b) => (a = follow(a), b = follow(b), a.id === b.id && (["signedbv", "unsignedbv"].includes(a.id) ? width(a) === width(b) : a.id === "array" ? alike(a.sub[0], b.sub[0]) && !!a.namedSub.size?.id && !!b.namedSub.size?.id && constant(a.namedSub.size) === constant(b.namedSub.size) : a === b || a.id === "bool" || a.id === "c_bool"));
    /** What is read or written behind a pointer has to be what is there, also behind (void *) or a vector */
    const direct = p => alike(follow(typeOf(p)).sub[0], follow(typeOf(bare(p))).sub[0]) ? p : fail(p, "other numbers behind a pointer");
    /** *(const T *) ((const uint8_t *) p + n) for a pointer p to T: p, and the number of bytes n */
    const byBytes = x => {
        const sum = x.id === "typecast" && isPointed(x) && x.sub[0].id === "+" ? x.sub[0] : null, start = sum?.sub.find(isPointed);
        if (start?.id !== "typecast" || follow(follow(typeOf(start)).sub[0]).id !== "unsignedbv" || width(follow(follow(typeOf(start)).sub[0])) !== 8 || sum.sub.length !== 2) return null;
        return kindOf(start.sub[0]) === "array" && bare(start.sub[0]).id === "symbol" && alike(follow(typeOf(x)).sub[0], follow(typeOf(start.sub[0])).sub[0]) ? [start.sub[0], sum.sub.find(y => y !== start)] : null;
    };
    const isNull = x => {
        while (x.id === "typecast" && follow(typeOf(x)).id === "pointer") x = x.sub[0];
        return x.id === "constant" && (x.namedSub.value.id === "NULL" || /^0+$/.test(x.namedSub.value.id));
    };
    const isPointed = x => !!x?.namedSub?.type && follow(typeOf(x)).id === "pointer";
    /** How a parameter is there in Lean: as a place if its function looks in front of it, or takes a difference. */
    const kindOfParameter = (body, name, pure = false) => {
        const isIt = x => isPointed(x) && (x = uncast(x), x.id === "symbol" ? nameOf(x) === name : x.id === "+" && x.sub.some(isIt));
        if (some(body, x => x.id === "-" && x.sub.some(isIt) || whole && isEffect(x, "function_call") && nameOf(x.sub[0]) === "memcpy" && isIt(x.sub[1].sub[0]))) return "pointer";
        // The others begin where their promise says object(). Then no number of a place is negative.
        return some(body, x => x.id === "+" && isIt(x) && x.sub.some(y => !isIt(y) && some(y, z => z.id === "unary-" || pure && z.id === "-" && isSigned(typeOf(z))))) ? "view" : "array";
    };
    /** Whether a function uses a signed number as a place behind this parameter, or gives it to another one that could */
    const signedPlaces = (body, name) => {
        const isIt = x => isPointed(x) && (x = uncast(x), x.id === "symbol" ? nameOf(x) === name : x.id === "+" && x.sub.some(isIt));
        const signed = y => {
            while (y.id === "typecast" && isSigned(typeOf(y)) && isSigned(follow(typeOf(y.sub[0])))) y = y.sub[0];
            const n = constant(y);
            return n !== null ? n < 0n : isSigned(typeOf(y)) && !(y.id === "typecast" && follow(typeOf(y.sub[0])).id === "unsignedbv" && width(typeOf(y)) > width(typeOf(y.sub[0])));
        };
        return some(body, x => x.id === "+" && isIt(x) && x.sub.some(y => !isIt(y) && signed(y)));
    };
    /** The text of the files and of the headers that they include */
    const texts = new Map(), read = file => {
        if (texts.has(file) || !existsSync(file)) return;
        texts.set(file, readFileSync(file, "utf8"));
        for (const [, name] of texts.get(file).matchAll(/^\s*#\s*include "([^"]+)"/gm)) read(resolve(file, "..", name));
    };
    if (whole) for (const file of source.split(" ")) read(resolve(native, file));
    // CBMC reads the code for another target. simd.h asks for it, but the functions in it are in `vectors`. This looks at each function
    // that is translated, and at everything outside of functions, such as macros.
    const sameThere = (file, text) => {
        const other = /\b(__has_feature|__wasm\w*|SIZE_MAX|U?LONG_MAX|long)\b/.exec(text.replace(/\/\*[^]*?\*\//g, "").replace(/\blong\s+long\b/g, ""));
        if (other && !file.endsWith("/simd.h")) throw new Error(`${file}: ${other[0]} isn't the same in WebAssembly`);
    };
    for (const [file, text] of texts) sameThere(file, text.replace(/^\{\n[^]*?^\}/gm, ""));
    const looked = symbol => {
        const file = resolve(symbol.location.file), lines = texts.get(file)?.split("\n").slice(symbol.location.line - 1);
        if (!lines) return fail(symbol.location, "a function from an unknown file");
        const end = lines.findIndex(l => l === "}" || /^INLINE .*\{ .* \}$/.test(l));
        sameThere(file, lines.slice(0, end + 1 || undefined).join("\n"));
        return symbol;
    };
    const ours = (name, symbol) => symbol?.location?.file?.endsWith("/simd.h") ? fail(symbol.location, `${name}() isn't the one for WebAssembly`) : symbol;
    /** Whether a function has a promise. Then its own proof shows that it never looks in front of an array. */
    const promised = name => {
        const [plain, other] = name.split("_in_"), own = other || Object.keys(symbols).some(n => n.startsWith(`${name}_in_`)); // two functions have this name
        const where = own ? [texts.get(resolve(symbols[name].location.file)) ?? ""] : [...texts.values()];
        return where.some(text => new RegExp(`\\b${own ? plain : name}\\([^;{}]*\\)\\s*(/\\*[^]*?\\*/\\s*)*PROMISE\\(`).test(text));
    };
    /** A pointer to the first number of a whole array or variable. Nothing is in front of it. */
    const isStart = v => (v = bare(v), isNull(v) || v.id === "symbol" || v.id === "address_of" && (v.sub[0].id === "symbol" || v.sub[0].id === "index" && v.sub[0].sub[0].id === "symbol" && constant(v.sub[0].sub[1]) === 0n));
    const kindOf = x => {
        x = bare(x);
        if (x.id === "symbol") return kinds.get(nameOf(x)) ?? "array";
        if (x.id === "before") return x.kind ?? "array";
        if (x.id === "member" || isNull(x)) return "pointer";
        if (x.id === "+") return kindOf(x.sub.find(isPointed));
        if (x.id === "address_of" && x.sub[0].id === "index" && x.sub[0].sub[0].id === "symbol") return typeof kinds.get(nameOf(x.sub[0].sub[0])) === "number" ? "pointer" : "array";
        return "array";
    };
    const integer = x => {
        while (x.id === "typecast" && isSigned(typeOf(x)) && width(typeOf(x)) > width(typeOf(x.sub[0]))) x = x.sub[0];
        return isSigned(follow(typeOf(x))) ? value(x) : `((${value(x)} : Nat) : Int)`;
    };
    /** The memory has bytes, so that a pointer to larger numbers would move by other steps. */
    const onlyBytes = type => (type = follow(type), type.id === "empty" || type.id === "unsignedbv" && width(type) === 8 || fail(type, "the memory only has bytes"));
    /** A pointer as a place in the memory, or in an array that nobody changes */
    const placeOf = (x, kind) => {
        x = bare(x);
        if (kind === "pointer" && isNull(x)) return "Pointer.nowhere";
        if (kind === "pointer") onlyBytes(follow(typeOf(x)).sub[0]);
        if (x.id === "+") { const p = x.sub.find(isPointed); return `(${placeOf(p, kind)}.move ${x.sub.filter(y => y !== p).map(integer).join(" + ")})`; }
        if (x.id === "address_of" && kindOf(x) === "pointer") return `(⟨${kinds.get(nameOf(x.sub[0].sub[0]))}, ${integer(x.sub[0].sub[1])}, false⟩ : Pointer)`;
        if (kindOf(x) === kind) return x.id === "before" ? x.name : x.id === "symbol" ? variable(x) : value(x);
        return kind === "view" && kindOf(x) === "array" ? `(⟨${arrayText(x)}, 0⟩ : View)` : fail(x, `this isn't a ${kind}`);
    };
    /** A pointer as the numbers from there on. One to a variable has only one. */
    const arrayText = x => {
        x = bare(x);
        if (x.id === "address_of" && x.sub[0].id === "index") {
            const [a, i] = x.sub[0].sub, from = natural(i), text = arrayValue(a);
            return from === "0" ? text : `(fun «array index» => ${text} (${from} + «array index»))`;
        }
        if (x.id === "address_of") return `(fun _ => ${value(x.sub[0])})`;
        return kindOf(x) === "array" ? value(x) : fail(x, "this isn't an array");
    };
    const arrayValue = a => a.id === "symbol" && typeof kinds.get(nameOf(a)) === "number" ? `(fun «array index» => ${memory()} ${kinds.get(nameOf(a))} («array index» : Nat))` : value(a);
    const pointed = (x, kind) => kind === "array" ? arrayText(x) : placeOf(x, kind);
    const variable = x => {
        const name = nameOf(x), symbol = symbols[name];
        if (known.has(name)) return known.get(name);
        if (name.startsWith("any_")) {
            used.Any.set(camel(name.slice(4)), leanType(symbol.type));
            return `any.${camel(name.slice(4))}`;
        }
        if (!symbol.isStaticLifetime) fail(x, "unknown variable");
        if (isConstant(symbol.type)) {
            if (symbol.value.id === "struct") {
                const own = leanType(symbol.type, name);
                constants.set(camel(name), `def ${camel(name)} : ${own} := ${value(symbol.value)}`);
                return camel(name);
            }
            if (symbol.value.id !== "array") fail(symbol.value, "unknown table");
            tables.set(camel(name), `def ${camel(name)} : ${tableType(symbol.type)} := ${value(symbol.value)}`);
            return camel(name);
        }
        if (whole) fail(x, "a variable outside of the function");
        used.State.set(camel(name), leanType(symbol.type, name));
        return `s.${camel(name)}`;
    };

    /** A table is an array of numbers or of smaller tables. */
    const tableType = t => t.id === "array" ? `Array ${t.sub[0].id === "array" ? `(${tableType(t.sub[0])})` : leanType(t.sub[0])}` : leanType(t);
    const isConstant = t => Boolean(t.namedSub?.["#constant"] || follow(t).namedSub?.["#constant"]) || t.id === "array" && isConstant(t.sub[0]);
    const isTable = x => x.id === "index" ? isTable(x.sub[0]) : x.id === "symbol" && tables.has(value(x));

    /** A number that is known now, or null */
    const constant = x => {
        if (x.id === "typecast" && ["signedbv", "unsignedbv"].includes(typeOf(x).id)) {
            const n = constant(x.sub[0]);
            return n === null ? null : typeOf(x).id === "unsignedbv" ? BigInt.asUintN(width(typeOf(x)), n) : BigInt.asIntN(width(typeOf(x)), n);
        }
        if (!x.namedSub?.type || !["signedbv", "unsignedbv"].includes(typeOf(x).id)) return null;
        const bits = width(typeOf(x)), fitting = n => typeOf(x).id === "unsignedbv" ? BigInt.asUintN(bits, n) : BigInt.asIntN(bits, n);
        if (x.id === "constant") return fitting(BigInt("0x" + x.namedSub.value.id));
        const parts = (x.id in operations || whole && x.id === "-") && x.sub.map(constant);
        if (!parts || parts.includes(null) || x.id === "lshr" && parts[0] < 0n) return null;
        const all = x.id === "bitnot" ? ~parts[0] : parts.reduce(operations[x.id] ?? ((a, b) => a - b));
        // A signed number that doesn't fit is left to CBMC, which refuses it.
        return typeOf(x).id === "signedbv" && fitting(all) !== all ? null : fitting(all);
    };

    /** An expression without effects */
    const value = x => {
        const n = constant(x), type = x.namedSub?.type && follow(typeOf(x)), [a, b, c] = x.sub ?? [];
        if (n !== null) return n < 0n ? `(${n})` : `${n}`;
        const signed = type && isSigned(type), size = !signed && type?.id === "unsignedbv" && `2 ^ ${width(type)}`, all = join => `(${x.sub.map(value).join(` ${join} `)})`;
        if (whole && isPointed(x) && isMemory(typeOf(x)) && x.id !== "symbol" && x.id !== "member" && kindOf(x) !== "array") return placeOf(x, kindOf(x));
        if (whole && x.id === "notequal" && isPointed(a) && isNull(b)) return `(!${placeOf(a, "pointer")}.null)`;
        if (whole && x.id === "-" && isPointed(a)) return `(${placeOf(a, "pointer")}.place - ${placeOf(b, "pointer")}.place)`;
        const rest = text => size ? `(${text} % ${size})` : text, count = () => isSigned(follow(typeOf(b))) ? `${value(b)}.toNat`.replace(/^(\d+)\.toNat$/, "$1") : value(b);
        switch (x.id) {
        case "symbol": return variable(x);
        case "member": return `${value(a)}.${camel(x.namedSub.component_name.id)}`;
        case "dereference": {
            const [numbers, offset] = whole && byBytes(a) || [];
            if (numbers) return `(atByte ${bytes(type)} ${arrayText(numbers)} ${natural(offset)})`;
            direct(a);
            if (!isMemory(typeOf(a))) return value(a);
            if (whole && kindOf(a) !== "array") {
                const p = bare(a), root = p.id === "+" ? p.sub.find(isPointed) : p, n = p.id === "+" ? p.sub.filter(y => y !== root).map(integer).join(" + ") : "0", kind = kindOf(a);
                return kind === "view" ? `(${placeOf(root, kind)}.get ${n})` : `(${placeOf(root, kind)}.read ${memory()} ${n})`;
            }
            const [start, places] = place(a);
            return `(${start} ${places.length > 1 ? `(${places.join(" + ")})` : places[0] ?? "0"})`;
        }
        case "compound_literal": return value(a);
        case "address_of": if (current && a.id === "index" && constant(a.sub[1]) === 0n) return value(a.sub[0]); // an array as an argument
            return follow(typeOf(a)).id === "struct" ? value(a) : fail(x, "an address");
        case "struct": {
            const own = leanType(typeOf(x));
            return `({ ${members(type).map(([c, i]) => `${camel(c.namedSub.name.id)} := ${value(x.sub[i])}`).join(", ")} } : ${own})`;
        }
        case "array": return `#[${x.sub.map(value).join(", ")}]`;
        case "index": if (a.id === "symbol" && typeof kinds.get(nameOf(a)) === "number") return `(${memory()} ${kinds.get(nameOf(a))} ${integer(b)})`;
            return isTable(a) ? `${value(a)}[${natural(b)}]!` : `(${value(a)} ${natural(b)})`;
        case "typecast": return converted(a, type, x);
        case "if": return `((if ${value(a)} then ${value(b)} else ${value(c)}) : ${leanType(type.id === "struct" ? typeOf(x) : type)})`;
        case "=": return `(${value(a)} == ${value(b)})`;
        case "notequal": return `(${value(a)} != ${value(b)})`;
        case "<": case ">": case "<=": case ">=":
            // CBMC proves that both are places in the same array.
            if (isPointed(a)) return `(decide (${placeOf(a, "pointer")}.place ${{ "<=": "≤", ">=": "≥" }[x.id] ?? x.id} ${placeOf(b, "pointer")}.place))`;
            return `(decide (${value(a)} ${{ "<=": "≤", ">=": "≥" }[x.id] ?? x.id} ${value(b)}))`;
        case "and": return all("&&");
        case "or": return all("||");
        case "not": return `(!${value(a)})`;
        case "+": case "*": {
            if (!isMemory(typeOf(x))) return rest(all(x.id));
            const [start, places] = place(x);
            return `(fun «array index» => ${start} (${[...places, "«array index»"].join(" + ")}))`;
        }
        case "-": return signed ? all("-") : `((${value(a)} + (${size} - ${value(b)})) % ${size})`;
        case "unary-": return signed ? `(-${value(a)})` : fail(x, "the negative of an unsigned number");
        case "/": return signed ? `(${value(a)}.tdiv ${value(b)})` : all("/");
        case "mod": return signed ? `(Int.tmod ${value(a)} ${value(b)})` : all("%");
        case "shl": return signed ? `(${whole ? value(a).replace(/^\d+$/, "($& : Int)") : value(a)} * 2 ^ ${count()})` : rest(`(${value(a)} <<< ${count()})`);
        case "lshr": case "ashr": return `(${value(a)} >>> ${count()})`;
        // The bits of a signed number are those of the unsigned one modulo the same power of two.
        case "bitand": case "bitor": case "bitxor": return signed ? converted(unsigned(x, width(type)), type, x) : all({ bitand: "&&&", bitor: "|||", bitxor: "^^^" }[x.id]);
        case "bitnot": return signed ? fail(x, "bits of a signed number") : `(${size} - 1 - ${value(a)})`;
        case "side_effect": if (whole && isEffect(x, "function_call") && nameOf(x.sub[0]) in vectors) return vectors[nameOf(x.sub[0])](...x.sub[1].sub);
            if (isEffect(x, "function_call") && nameOf(x.sub[0]) !== "__builtin_expect") return called(x, false);
        // The value of x++ from before
        }
        if (x.id === "before") return x.name;
        if (whole && x.id === "rol") return `(rolled ${width(type)} ${value(a)} ${value(b)})`;
        if (whole && isEffect(x, "function_call") && nameOf(x.sub[0]) === "__builtin_expect") return value(x.sub[1].sub[0]);
        if (x.id === "count_leading_zeros") return `(${width(typeOf(a)) - 1} - Nat.log2 ${value(a)} : Int)`;
        if (whole && x.id === "count_trailing_zeros") return `(trailingZeros ${width(typeOf(a))} ${value(a)} : Int)`;
        return fail(x, "unknown expression");
    };
    /** The instructions for vectors that whole functions can use */
    const vectors = {
        wasm_u32x4_splat: a => `(fun _ => ${value(a)})`, wasm_i32x4_ne: (a, b) => `(Four.differ ${value(a)} ${value(b)})`, wasm_i32x4_bitmask: a => `(Four.mask ${value(a)})`,
        wasm_v128_load: p => width(follow(follow(typeOf(bare(p))).sub[0])) === 32 ? arrayText(p) : fail(p, "a vector of other numbers"),
    };
    /** The variable and the members in front of a place, up to the first array: "f::r.n" for r->n */
    const pathOf = x => x.id === "member" ? `${pathOf(x.sub[0])}.${x.namedSub.component_name.id}` : ["index", "typecast", "dereference", "address_of"].includes(x.id) ? pathOf(x.sub[0]) : x.id === "+" ? pathOf(x.sub.find(isPointed) ?? fail(x, "unknown place")) : x.id === "symbol" ? nameOf(x) : fail(x, "unknown place");
    /** Whether an expression looks at a place, or at something in it or around it */
    const mentions = (x, path) => {
        if (!x || typeof x !== "object") return false;
        if (x.id === "member" && ["symbol", "member", "dereference"].includes(x.sub[0].id) || x.id === "symbol") {
            let inner = x;
            while (inner.id === "member") inner = inner.sub[0];
            if (inner.id === "dereference" && inner.sub[0].id === "symbol") inner = inner.sub[0];
            if (inner.id === "symbol") { const own = pathOf(x); return own === path || own.startsWith(`${path}.`) || path.startsWith(`${own}.`); }
        }
        return (x.sub ?? []).some(y => mentions(y, path));
    };
    /** Where a pointer to numbers points: its first one, and the numbers of places behind that */
    const place = x => {
        if (x.id !== "+") return [value(x), []];
        const [first, ...others] = x.sub.toSorted((a, b) => (follow(typeOf(b)).id === "pointer") - (follow(typeOf(a)).id === "pointer")), [start, places] = place(first);
        return [start, [...places, ...others.map(natural)].filter(n => n !== "0")];
    };
    // An index can be a number that the compiler has made longer.
    const natural = x => {
        while (x.id === "typecast" && isSigned(typeOf(x)) && typeOf(x.sub[0]).id === "unsignedbv" && width(typeOf(x)) > width(typeOf(x.sub[0]))) x = x.sub[0];
        while (x.id === "typecast" && isSigned(typeOf(x)) && typeOf(x.sub[0]).id === "signedbv" && width(typeOf(x)) >= width(typeOf(x.sub[0]))) x = x.sub[0];
        const n = constant(x);
        return n !== null ? `${n}` : isSigned(follow(typeOf(x))) ? `${value(x)}.toNat` : value(x);
    };
    const converted = (x, to, whole) => {
        const from = follow(typeOf(x));
        if (from.id === "pointer" && to.id === "pointer") return bare(whole), value(x);
        if (from.id === "pointer" && to.id === "unsignedbv" && x.id === "symbol") {
            const name = camel(`address of ${nameOf(x).split("::").pop()}`.replaceAll(" ", "_"));
            used.Any.set(name, "Nat");
            return `(any.${name} % 2 ^ ${width(to)})`;
        }
        const text = value(x);
        if (to.id === "bool") return from.id === "bool" ? text : `(${text} != 0)`;
        if (from.id === "bool") return isSigned(to) ? `(${text}.toNat : Int)` : `${text}.toNat`;
        if (!["signedbv", "unsignedbv", "c_enum"].includes(from.id) || !["signedbv", "unsignedbv", "c_enum"].includes(to.id)) return fail(whole, "unknown conversion");
        if (isSigned(to)) {
            if (isSigned(from)) return width(to) >= width(from) ? text : `(Int.bmod ${text} (2 ^ ${width(to)}))`;
            return width(to) > width(from) ? `((${text} : Nat) : Int)` : `(Int.bmod ((${text} : Nat) : Int) (2 ^ ${width(to)}))`;
        }
        if (isSigned(from)) return `(${text} % 2 ^ ${width(to)}).toNat`;
        return width(to) >= width(from) ? text : `(${text} % 2 ^ ${width(to)})`;
    };
    const unsigned = (x, bits) => {
        const type = { id: "unsignedbv", namedSub: { width: { id: String(bits) } } };
        return { ...x, namedSub: { type }, sub: x.sub.map(y => ({ id: "typecast", namedSub: { type }, sub: [y] })) };
    };
    const called = (x, changes) => {
        const [f, { sub: values = [] }] = x.sub, name = nameOf(f);
        if (define(name).changes !== changes) fail(x, changes ? "nothing uses this value" : "a value and an effect");
        return `(${[camel(name), ...whole ? [] : ["any", "s"], ...values.map((v, i) => whole && isMemory(typeOf(v)) ? done.get(name).kept[i] && argument(parametersOf(name)[i], done.get(name).kinds[i], v, done.get(name).signed[i]) : done.get(name).kept[i] && value(v)).filter(Boolean)].join(" ")})`;
    };

    /** The parameter of the current function that points to the only structure which it changes, if there is one */
    let written = null;
    const changesPlace = (x, name) => !!x && typeof x === "object" && ((x.id === "side_effect" && /^(assign|(pre|post)(in|de)crement)/.test(statementOf(x)) && rootOf(x.sub[0]) === name) || (x.sub ?? []).some(y => changesPlace(y, name)));
    const rootOf = x => x.id === "member" || x.id === "index" ? rootOf(x.sub[0]) : x.id === "dereference" && x.sub[0].id === "symbol" ? nameOf(x.sub[0]) : null;

    /** Functions that get a state of their own: those with loops, and those that change what a parameter points to */
    const hasLoop = x => !!x && typeof x === "object" && (isCode(x, "for") || isCode(x, "while") || (x.sub ?? []).some(hasLoop));
    const parametersOf = name => symbols[name].type.namedSub.parameters.sub ?? [], isStructure = type => follow(type).id === "pointer" && follow(follow(type).sub[0]).id === "struct";
    /** Small functions that only change the structure of their parameter, and maybe the memory. In Lean, they return them. */
    const isChanger = name => whole && symbols[name]?.value?.id === "code" && symbols[name].type.namedSub.return_type.id === "empty" && parametersOf(name).filter(p => isPointed({ namedSub: { type: typeOf(p) } })).length === 1 &&
        parametersOf(name).some(p => isStructure(typeOf(p)) && !isConstant(follow(typeOf(p)).sub[0])) && !some(symbols[name].value, x => x.id === "code" && !["block", "expression", "skip"].includes(statementOf(x)) || x.id === "index") &&
        !some(symbols[name].value, x => isEffect(x, "function_call") && nameOf(x.sub[0]) !== "memcpy" && !isChanger(nameOf(x.sub[0])));
    const impure = new Map();
    const isWhole = name => {
        if (!whole || symbols[name]?.value?.id !== "code" || given.includes(name) || name in vectors) return false;
        if (!impure.has(name)) impure.set(name, !isChanger(name) && (symbols[name].type.namedSub.return_type.id === "empty" || hasLoop(symbols[name].value) || some(symbols[name].value, x => x.id === "side_effect" &&
            (isEffect(x, "function_call") ? isGiven(x) || isChanger(nameOf(x.sub[0])) || isWhole(nameOf(x.sub[0])) : some(x.sub[0], y => y.id === "dereference")))));
        return impure.get(name);
    };
    const isGiven = x => isEffect(x, "function_call") && given.includes(nameOf(x.sub[0]));
    /** Arguments with at most one effect, about which the others know nothing */
    const argumentsOf = x => {
        const all = (x.sub[1].sub ?? []).map(v => hasEffect(v) ? effects(v, true) : [[], v]), first = all.filter(([lines]) => lines.length);
        if (first.length > 1 || first.length && all.some(([lines, v]) => !lines.length && rootsIn(first[0][1]).some(root => mentions(v, root)))) fail(x, "arguments that depend on their order");
        return [first[0]?.[0] ?? [], all.map(([, v]) => v)];
    };
    const structureOf = v => (v = bare(v), v.id === "address_of" ? v.sub[0] : v);
    const typeOfParameter = (p, kind) => isMemory(typeOf(p)) ? { array: `Nat → ${leanType(follow(typeOf(p)).sub[0])}`, view: "View", pointer: "Pointer" }[kind] : leanType(typeOf(p));
    const isBytes = v => bytes(follow(typeOf(bare(v))).sub[0]) === 1;
    const argument = (p, kind, v, signed) => isMemory(typeOf(p)) ? (follow(follow(typeOf(p)).sub[0]).id === "empty" ? !isBytes(v) && fail(v, "these aren't bytes") : isNull(v) || direct(v), signed && kind === "array" && !isStart(v) && fail(v, "maybe a negative place behind this pointer"), pointed(v, kind)) : isStructure(typeOf(p)) ? value(structureOf(v)) : value(v);
    /** The variables that a pointer points into, or whose numbers it has. All arrays in the memory are one. */
    const rootsAt = v => {
        v = bare(v);
        if (isNull(v)) return [];
        const all = v.id === "before" ? v.roots : [pathOf(v)];
        return all.flatMap(path => { const name = path.split(".")[0]; return typeof kinds.get(name) === "number" ? ["memory"] : views.has(name) ? [...views.get(name)] : [path]; });
    };
    const overlap = (a, b) => a === b || a.startsWith(`${b}.`) || b.startsWith(`${a}.`);
    /** In Lean, each argument has its own numbers, except for places in the memory. So none that changes can be there twice. */
    const separate = (x, parameters, kindsOf, values, deep) => {
        const all = parameters.flatMap((p, i) => follow(typeOf(p)).id !== "pointer" ? [] : kindsOf[i] === "pointer" ? [] : [{ changes: !isConstant(follow(typeOf(p)).sub[0]), places: rootsAt(values[i]) }]);
        if (all.some((a, i) => all.slice(i + 1).some(b => (a.changes || b.changes) && a.places.some(p => b.places.some(q => overlap(p, q)))))) fail(x, "the same array or structure for two parameters");
        if (deep && all.some(a => a.places.includes("memory"))) fail(x, "an array in the memory for a function that changes the memory");
    };
    /** What a call changes in the caller: for each such argument, its name and how to give it the value from `field` */
    /** The array that a pointer to numbers points into, and the place there */
    const region = v => {
        v = bare(v);
        if (v.id === "symbol") return kindOf(v) === "array" ? [v, "0"] : null;
        if (v.id === "address_of" && v.sub[0].id === "index") return kindOf(v) === "array" ? [v.sub[0].sub[0], natural(v.sub[0].sub[1])] : null;
        const inner = v.id === "+" && region(v.sub.find(isPointed)), more = inner && v.sub.filter(y => !isPointed(y));
        return inner ? [inner[0], more.length === 1 ? inner[1] === "0" ? natural(more[0]) : `(${inner[1]} + ${natural(more[0])})` : fail(v, "unknown place")] : null;
    };
    /** Some numbers of an array get other values, or all from this place on. The others stay. */
    const partly = ([root, from], count, text) => update(root, `fun «array index» => if ${from} ≤ «array index»${count === null ? "" : ` ∧ «array index» < ${from} + ${count}`} then ${text} else ${arrayValue(root)} «array index»`);
    const comesBack = (parameters, kindsOf, values, field) => parameters.flatMap((p, i) => {
        const v = bare(values[i]);
        if (follow(typeOf(p)).id !== "pointer" || isConstant(follow(typeOf(p)).sub[0]) || isMemory(typeOf(p)) && kindsOf[i] !== "array") return [];
        const from = `${field}.${camel(p.namedSub["#base_name"].id)}`;
        if (!isMemory(typeOf(p))) return [update(structureOf(v), from)];
        if (v.id === "address_of" && v.sub[0].id !== "index") return [update(v.sub[0], `(${from} 0)`)];
        const part = region(v) ?? fail(v, "unknown place");
        return [part[1] === "0" ? update(part[0], from) : partly(part, null, `${from} («array index» - ${part[1]})`)];
    });
    const rootsOf = (name, parameters, values) => [name, ...parameters.flatMap((p, i) => follow(typeOf(p)).id === "pointer" && !isConstant(follow(typeOf(p)).sub[0]) ? [pathOf(values[i])] : [])];
    const setMemory = text => { memory(); touched.add("memory"); return current ? `let s := { s with memory := ${text} }` : `let memory := ${text}`; };
    /** A call of one of them in another one. A field has its state, with any values before the first call. */
    const inner = x => {
        const name = nameOf(x.sub[0]), field = camel(name), own = title(name), parameters = parametersOf(name), [first, values] = argumentsOf(x);
        defineWhole(name);
        separate(x, parameters, wholes.get(name).kinds, values, wholes.get(name).memory);
        const callee = wholes.get(name), before = parameters.map((p, i) => `${camel(p.namedSub["#base_name"].id)} := ${argument(p, callee.kinds[i], values[i], callee.signed[i])}`);
        if (callee.memory) before.push(`memory := ${memory()}`);
        if (callee.given) scope.given = true, before.push("calls := s.calls");
        used.State.set(field, `${own}.State`);
        return [[...first, `let s := { s with ${field} := ${own}.run ${callee.given ? "others " : ""}fuel { s.${field} with ${before.join(", ")} } }`, ...callee.memory ? [setMemory(`s.${field}.memory`)] : [], ...callee.given ? [`let s := { s with calls := s.${field}.calls }`] : [],
            ...comesBack(parameters, callee.kinds, values, `s.${field}`)],
        { id: "before", name: `s.${field}.result`, roots: rootsOf(name, parameters, values), kind: isMemory(typeOf(x)) ? "pointer" : undefined, namedSub: { type: typeOf(x) } }];
    };
    /** A call of a function that is only given. Each call has another number, so that the same arguments can give something else.
     *  Those with a structure that reaches more than itself see the memory, and can change it. */
    const givens = new Map();
    const givenCall = x => {
        const name = nameOf(x.sub[0]), field = camel(name), parameters = parametersOf(name), all = parameters.map(() => "array"), [first, values] = argumentsOf(x), type = typeOf(x);
        const deep = parameters.some(p => isStructure(typeOf(p)) && reaches(follow(follow(typeOf(p)).sub[0])));
        separate(x, parameters, all, values, deep);
        if (!givens.has(name)) {
            const back = parameters.filter(p => follow(typeOf(p)).id === "pointer" && !isConstant(follow(typeOf(p)).sub[0])).map(p => `  ${camel(p.namedSub["#base_name"].id)} : ${typeOfParameter(p, "array")}`);
            if (deep) back.push("  memory : Memory");
            if (type.id !== "empty") back.push(`  result : ${leanType(type)}`);
            givens.set(name, [`/-- What ${name}() changes and returns -/\nstructure ${title(name)}Gave where\n${back.join("\n")}\n  deriving Inhabited`,
                `  ${field} : ${["(calls : Nat)", ...deep ? ["Memory"] : [], ...parameters.map(p => `(${typeOfParameter(p, "array")})`)].join(" → ")} → ${title(name)}Gave`]);
        }
        scope.given = true;
        used.State.set(field, `${title(name)}Gave`);
        return [[...first, `let s := { s with ${field} := others.${[field, "s.calls", ...deep ? [memory()] : [], ...parameters.map((p, i) => argument(p, "array", values[i]))].join(" ")}, calls := s.calls + 1 }`, ...deep ? [setMemory(`s.${field}.memory`)] : [], ...comesBack(parameters, all, values, `s.${field}`)],
            { id: "before", name: `s.${field}.result`, roots: rootsOf(name, parameters, values), kind: isMemory(type) ? "pointer" : undefined, namedSub: { type } }];
    };
    /** A call of a function that returns the structure which it changes */
    const changer = x => {
        const name = nameOf(x.sub[0]), parameters = parametersOf(name), values = x.sub[1].sub;
        if (values.some(hasEffect)) fail(x, "an effect in an argument");
        define(name);
        const at = parameters.findIndex(p => follow(typeOf(p)).id === "pointer"), target = structureOf(values[at]), deep = done.get(name).memory;
        const call = [camel(name), ...deep ? [memory()] : [], ...parameters.map((p, i) => argument(p, done.get(name).kinds[i] ?? "array", values[i], done.get(name).signed[i]))].join(" ");
        if (!current && !(values[at].id === "symbol" && nameOf(values[at]) === written)) fail(x, "a second place that changes");
        const set = text => current ? update(target, text) : `let ${known.get(written)} := ${text}`;
        return deep ? [`let after := ${call}`, setMemory("after.1"), set("after.2")] : [set(`(${call})`)];
    };
    const bytes = type => (type = follow(type), type.id === "array" ? Number(constant(type.namedSub.size)) * bytes(type.sub[0]) : width(type) / 8);
    const zeros = type => (type = follow(type), type.id === "array" ? `fun _ => ${zeros(type.sub[0])}` : ["signedbv", "unsignedbv"].includes(type.id) ? "0" : fail(type, "zeros"));
    const isZero = x => x.id === "array" ? x.sub.every(isZero) : x.id === "array_of" ? isZero(x.sub[0]) : constant(x) === 0n;
    /** memset() of an array to zeros, and memcpy() of a whole array or of the bytes of a number */
    const copy = x => {
        const [to, from] = x.sub[1].sub.map(v => isPointed(v) ? bare(v) : v), size = Number(constant(x.sub[1].sub[2]) ?? -1n), first = v => v.id === "address_of" && v.sub[0].id === "index" && constant(v.sub[0].sub[1]) === 0n ? v.sub[0].sub[0] : null, a = first(to);
        const each = v => bytes(follow(typeOf(v)).sub[0]), into = !a || a && bytes(typeOf(a)) !== size ? isPointed(to) && !(to.id === "address_of" && to.sub[0].id !== "index") && region(to) : null;
        if (into && size > 0 && size % each(to) === 0 && nameOf(x.sub[0]) === "memset" && constant(from) === 0n) return [partly(into, size / each(to), `(${zeros(follow(typeOf(to)).sub[0])})`)];
        if (into && size > 0 && size % each(to) === 0 && nameOf(x.sub[0]) === "memcpy" && isPointed(from) && kindOf(from) === "array" && alike(follow(typeOf(to)).sub[0], follow(typeOf(from)).sub[0]))
            return [partly(into, size / each(to), `${arrayText(from)} («array index» - ${into[1]})`)];
        if (nameOf(x.sub[0]) === "memset") return a && constant(from) === 0n && bytes(typeOf(a)) === size ? [update(a, zeros(typeOf(a)))] : fail(x, "unknown memset()");
        if (from.id === "address_of" && !first(from) && kindOf(to) === "pointer" && follow(typeOf(from.sub[0])).id === "unsignedbv" && bytes(typeOf(from.sub[0])) === size)
            return [setMemory(`${placeOf(to, "pointer")}.store ${memory()} ${size} ${value(from.sub[0])}`)];
        if (to.id === "address_of" && !first(to) && follow(typeOf(to.sub[0])).id === "unsignedbv" && bytes(typeOf(to.sub[0])) === size && kindOf(from) === "array" && from.id !== "address_of") {
            const each = bytes(follow(typeOf(from)).sub[0]);
            return [update(to.sub[0], `partsOf ${8 * each} ${size / each} ${arrayText(from)}`)];
        }
        const b = first(from);
        if (!a || !b || bytes(typeOf(a)) !== size || bytes(typeOf(b)) !== size || leanType(typeOf(a)) !== leanType(typeOf(b)) || bytes(typeOf(a).sub[0]) !== bytes(typeOf(b).sub[0])) return fail(x, "unknown memcpy()");
        return [update(a, arrayValue(b))];
    };
    const isCopy = x => isEffect(x, "function_call") && ["memset", "memcpy"].includes(nameOf(x.sub[0]));

    /** The next state of a whole function when this place gets another value */
    const update = (x, text) => {
        const some = (array, at) => `fun «array index» => if «array index» = ${at} then ${text} else ${array} «array index»`;
        switch (x.id) {
        case "symbol": {
            const block = kinds.get(nameOf(x)), own = variable(x);
            touched.add(nameOf(x));
            if (typeof block === "number") return text === zeros(typeOf(x)) ? setMemory(`${memory()}.clear ${block}`) : fail(x, "an array in the memory");
            return own.startsWith("s.") ? `let s := { s with ${own.slice(2)} := ${text} }` : fail(x, "unknown place");
        }
        case "member": return update(x.sub[0], `{ ${value(x.sub[0])} with ${camel(x.namedSub.component_name.id)} := ${text} }`);
        case "index": return x.sub[0].id === "symbol" && typeof kinds.get(nameOf(x.sub[0])) === "number" ? fail(x, "an array in the memory") : update(x.sub[0], some(value(x.sub[0]), natural(x.sub[1])));
        case "dereference": {
            const p = bare(direct(x.sub[0]));
            if (!isMemory(typeOf(p))) return p.id === "symbol" ? update(p, text) : fail(x, "unknown place");
            if (kindOf(p) === "pointer") return setMemory(`${placeOf(p, "pointer")}.store ${memory()} ${bytes(typeOf(x))} ${text}`);
            if (kindOf(p) !== "array") return fail(x, "a number behind a pointer");
            const [start, places] = where(p), root = p.id === "+" ? p.sub.find(isPointed) : p;
            return bare(root).id === "symbol" ? update(bare(root), some(start, places.length > 1 ? `(${places.join(" + ")})` : places[0] ?? "0")) : fail(x, "unknown place");
        }
        }
        return fail(x, "unknown place");
    };

    /** This view now shows an array that others can change */
    const shows = (name, x) => { const all = rootsAt(x); views.set(name, new Set([...views.get(name) ?? [], ...all])); };
    /** The next state after an assignment to this place */
    const where = place;
    const changed = (place, text, from) => {
        const path = [];
        if (isPointed(place)) {
            if (!isMemory(typeOf(place)) || kindOf(place) === "array") fail(place, "another place for a pointer");
            if (kindOf(place) === "view") shows(nameOf(place), from ?? place);
        }
        let whole = place;
        if (written) {
            for (; whole.id === "member"; whole = whole.sub[0]) path.unshift(camel(whole.namedSub.component_name.id));
            if (!(whole.id === "dereference" && whole.sub[0].id === "symbol" && nameOf(whole.sub[0]) === written)) fail(place, "a second place that changes");
            const own = known.get(written);
            return `let ${own} := ${path.length ? `{ ${own} with ${path.join(".")} := ${text} }` : text}`;
        }
        if (current) return update(place, text);
        // A function without loops can give its own variables other values.
        if (program.whole && place.id === "symbol" && known.has(nameOf(place)) && !isPointed(place)) return `let ${known.get(nameOf(place))} := ${text}`;
        if (whole.id === "index") whole = whole.sub[0];
        for (; whole.id === "member"; whole = whole.sub[0]) path.unshift(camel(whole.namedSub.component_name.id));
        const first = whole.id === "symbol" ? variable(whole) : "";
        if (!first.startsWith("s.") || place.id === "index" && path.length && !memberArrays) return fail(place, "unknown place");
        const field = [first.slice(2), ...path].join(".");
        // The index and the value can both use a C variable called i.
        const next = place.id === "index" ? `fun «array index» => if «array index» = ${natural(place.sub[1])} then ${text} else s.${field} «array index»` : text;
        return `let s := { s with ${field} := ${next} }`;
    };

    /** Effects come first, and then the rest of the expression sees the new values. */
    const rootsIn = x => x?.id === "before" ? x.roots : (x?.sub ?? []).flatMap(rootsIn);
    const apart = (x, before, others) => rootsIn(before).some(root => others.some(y => mentions(y, root))) ? fail(x, "a value from before and after a change") : null;
    /** a[a[0]] can be another place after a change. */
    const moves = x => {
        const numbers = y => y.id === "index" ? [y.sub[1], ...numbers(y.sub[0])] : ["member", "typecast", "dereference", "address_of"].includes(y.id) ? numbers(y.sub[0]) : y.id === "+" ? y.sub.flatMap(z => isPointed(z) ? numbers(z) : [z]) : [];
        return numbers(x).some(y => mentions(y, pathOf(x)));
    };
    const effects = (x, inside = false, alone = false) => {
        if (current && !alone && x.id === "side_effect" && !isEffect(x, "function_call") && moves(x.sub[0])) fail(x, "a place that depends on its own value");
        if (current && isEffect(x, "function_call") && isWhole(nameOf(x.sub[0]))) return inner(x);
        if (current && isGiven(x)) return givenCall(x);
        if (isEffect(x, "assign")) {
            // a = b = 0
            const inner = current ? effects(x.sub[1], hasEffect(x.sub[1]) && !isEffect(x.sub[1], "assign")) : effects(x.sub[1]);
            if (!inner[1]) fail(x, "nothing to assign");
            const [first, to] = current ? effects(x.sub[0]) : [[], x.sub[0]];
            if (first.length && inner[0].length) fail(x, "effects on both sides");
            if (current) apart(x, to, [x.sub[1]]), apart(x, inner[1], [x.sub[0]]);
            return [[...inner[0], ...first, changed(to, value(inner[1]), inner[1])], to];
        }
        const operation = { assign_bitor: "bitor", "assign+": "+", "assign-": "-", ...whole ? { assign_bitand: "bitand", assign_shl: "shl", assign_lshr: "lshr" } : {} }[x.id === "side_effect" ? statementOf(x) : ""];
        if (operation && current) {
            const [first, now] = effects(x.sub[1], true);
            if (hasEffect(x.sub[0])) fail(x, "an effect in a place");
            apart(x, now, [x.sub[0]]);
            return [[...first, changed(x.sub[0], value({ id: operation, namedSub: { type: typeOf(x.sub[0]) }, sub: [x.sub[0], now] }))], x.sub[0]];
        }
        if (operation) return [[changed(x.sub[0], value({ id: operation, namedSub: { type: typeOf(x.sub[0]) }, sub: x.sub }))], x.sub[0]];
        const step = { preincrement: "+", postincrement: "+", predecrement: "-", postdecrement: "-" }[x.id === "side_effect" ? statementOf(x) : ""];
        if (step && current && hasEffect(x.sub[0])) {
            // For array[f()]++ do the call once, before reading the
            // selected element. No other operand may see the change.
            if (inside) fail(x, "an increment with another effect inside");
            const [first, place] = effects(x.sub[0], true);
            if (!place || hasEffect(place) || !first.length) fail(x, "unknown effect in an index");
            const [lines, result] = effects({ ...x, sub: [place] });
            return [[...first, ...lines], result];
        }
        if (step) {
            const type = typeOf(x.sub[0]), one = { id: "constant", namedSub: { type: isPointed(x.sub[0]) ? { id: "signedbv", namedSub: { width: { id: "32" } } } : type, value: { id: "1" } } };
            const next = changed(x.sub[0], value({ id: step, namedSub: { type }, sub: [x.sub[0], one] }));
            if (statementOf(x).startsWith("pre")) return [[next], x.sub[0]];
            return current && inside ? [[`let before := ${value(x.sub[0])}`, next], { id: "before", name: "before", roots: [pathOf(x.sub[0])], namedSub: { type } }] : [[next], null];
        }
        if (!x.sub?.length || x.id === "side_effect" && !(current && isEffect(x, "function_call"))) return [[], x];
        if (current) {
            // A conditional evaluates just one arm. Bring both its value
            // and the state with the updated output parameter back.
            if (x.id === "if" && hasEffect(x)) {
                if (hasEffect(x.sub[0]) || isPointed(x)) fail(x, "an effect in a test or a pointer");
                const chosen = "«chosen value»", [test, yes, no] = x.sub;
                const arms = [yes, no].map(y => effects(y, true));
                if (!arms.every(([lines, v]) => v && (!lines.length || rootsIn(v).length))) fail(x, "unknown effect in a choice");
                const arm = ([lines, v]) => indented([...lines, `(s, (${value(v)} : ${leanType(typeOf(x))}))`].join("\n"));
                const line = `let (s, ${chosen}) := if ${value(test)} then\n${arm(arms[0])}\nelse\n${arm(arms[1])}`;
                return [[line], { id: "before", name: chosen, roots: arms.flatMap(([, v]) => rootsIn(v)), namedSub: { type: typeOf(x) } }];
            }
            // One effect somewhere in an expression, whose other parts don't look at what it changes
            const all = x.sub.map(y => hasEffect(y) ? effects(y, true) : [[], y]), some = all.filter(([lines]) => lines.length);
            if (!some.length) return [[], x];
            if (some.length > 1 || ["and", "or", "if"].includes(x.id) || !rootsIn(some[0][1]).length) fail(x, "an effect in the middle of an expression");
            apart(x, some[0][1], all.filter(([lines]) => !lines.length).map(([, y]) => y));
            return [some[0][0], { ...x, sub: all.map(([, y]) => y) }];
        }
        const [first, ...others] = x.sub, [before, now] = effects(first);
        if (now === null || others.some(o => effects(o)[0].length)) fail(x, "an effect in the middle of an expression");
        return [before, before.length ? { ...x, sub: [now, ...others] } : x];
    };

    const hasEffect = x => x && typeof x === "object" && (x.id === "side_effect" && !(isEffect(x, "function_call") && !isWhole(nameOf(x.sub[0])) && !isGiven(x) && !isCopy(x) && !isChanger(nameOf(x.sub[0]))) || (x.sub ?? []).some(hasEffect));
    const leaves = x => x && typeof x === "object" && (isCode(x, "return") || (x.sub ?? []).some(leaves));

    /** Whether the loop around this can end in the middle of a step */
    const jumps = x => !!x && typeof x === "object" && (isCode(x, "break") || !["for", "while", "switch"].some(y => isCode(x, y)) && (x.sub ?? []).some(jumps));
    /** A return in a loop. Without one there, a function has no `returned`. */
    const leavesLoop = x => !!x && typeof x === "object" && ((isCode(x, "for") || isCode(x, "while")) && leaves(x) || (x.sub ?? []).some(leavesLoop));
    const isChoice = x => x.id === "not" ? isChoice(x.sub[0]) : (x.id === "and" || x.id === "or") && hasEffect(x);
    const stops = (condition, yes, no) => ({ id: "code", namedSub: { statement: { id: "ifthenelse" } }, sub: [condition, yes, ...no ? [no] : []] }), gives = n => ({ id: "code", namedSub: { statement: { id: "return" } }, sub: [{ id: "constant", namedSub: { type: { id: "signedbv", namedSub: { width: { id: "32" } } }, value: { id: String(n) } } }] });
    const steps = x => x.id === "comma" ? x.sub.flatMap(steps) : [{ id: "code", namedSub: { statement: { id: "expression" } }, sub: [x] }];
    /** Whether a variable has the name of another one around it, or in it: f::1::2::i is inside of f::1, so it would hide f::1::i. */
    const hides = (full, short) => {
        const scope = name => name.slice(0, name.lastIndexOf("::") + 2);
        return [...known].some(([name, own]) => name !== full && own === short && name.split("::")[0] === full.split("::")[0] && (scope(name).startsWith(scope(full)) || scope(full).startsWith(scope(name))));
    };
    /** A variable of a whole function. Two with the same name need the same type. */
    const declare = (full, short, type) => {
        if (used.State.has(short) && used.State.get(short) !== type) throw new Error(`${source}: two variables ${short} with different types`);
        if (hides(full, `s.${short}`)) throw new Error(`${source}: a variable ${short} hides another one`);
        used.State.set(short, type);
        known.set(full, `s.${short}`);
    };

    /** Statements, and what comes behind them */
    const run = (list, end) => {
        if (!list.length) return end();
        const [x, ...rest] = list;
        if (x.id === "nil" || isCode(x, "skip")) return run(rest, end);
        if (x.id !== "code") fail(x, "unknown statement");
        switch (statementOf(x)) {
        case "block": return run([...x.sub, ...rest], end);
        case "decl": case "decl_block": {
            if (statementOf(x) === "decl_block") return run([...x.sub, ...rest], end);
            const [place, first] = x.sub, name = nameOf(place).split("::").pop();
            if (current) {
                const type = isPointed(place) && !isMemory(typeOf(place)) ? fail(x, "a variable for a pointer to a structure") : typeOf(place), pointer = isMemory(type) && (isConstant(follow(type).sub[0]) && !(first && isPointed(first) && kindOf(first) === "pointer") ? "view" : "pointer");
                if (pointer) kinds.set(nameOf(place), pointer);
                if (typeof kinds.get(nameOf(place)) === "number") known.set(nameOf(place), ""), first || fail(x, "an array in the memory without a value");
                else declare(nameOf(place), camel(name), pointer ? title(pointer) : leanType(type));
                // Nobody knows its value, not even that it is the one from the last time.
                if (!first) return `let s := { s with ${camel(name)} := unknown "${current}.${name}" }\n${run(rest, end)}`;
                if (first.id.startsWith("array") && !isZero(first)) fail(x, "an array with other values than zeros");
                if (first.id.startsWith("array")) return `${update(place, zeros(type))}\n${run(rest, end)}`;
                const [lines, now] = effects(first, true);
                if (pointer === "view") shows(nameOf(place), now);
                return `${[...lines, `let s := { s with ${camel(name)} := ${pointer ? placeOf(now, pointer) : value(now)} }`].join("\n")}\n${run(rest, end)}`;
            }
            if (!first) fail(x, "a variable without a value");
            if (isPointed(place)) fail(x, "a variable for a pointer");
            if (hides(nameOf(place), camel(name))) fail(x, "a variable that hides another one");
            const text = `let ${camel(name)} : ${leanType(typeOf(place))} := ${value(first)}`;
            known.set(nameOf(place), camel(name));
            return `${text}\n${run(rest, end)}`;
        }
        case "expression": {
            const [e] = x.sub;
            if (whole && e.id === "comma") return run([...steps(e), ...rest], end);
            if (e.id === "typecast" || e.id === "symbol") return hasEffect(e) ? fail(x, "unknown effect") : run(rest, end); // (void) x
            if (current && isEffect(e, "function_call") && (isWhole(nameOf(e.sub[0])) || isGiven(e))) return `${effects(e)[0].join("\n")}\n${run(rest, end)}`;
            if (current && isEffect(e, "statement_expression")) return run([e.sub[0], ...rest], end); // ({ … }) whose value nobody uses
            if (whole && isCopy(e)) return `${copy(e).join("\n")}\n${run(rest, end)}`;
            if (whole && isEffect(e, "function_call") && isChanger(nameOf(e.sub[0]))) return `${changer(e).join("\n")}\n${run(rest, end)}`;
            if (isEffect(e, "function_call")) {
                if (written && !/^__CPROVER/.test(nameOf(e.sub[0]))) fail(x, "a call between changes of a structure");
                if (/^__CPROVER_(assert|assume)$/.test(nameOf(e.sub[0]))) return hasEffect(e.sub[1]) ? fail(x, "unknown effect") : run(rest, end);
                return `let s := ${called(e, true)}\n${run(rest, end)}`;
            }
            const [changes, left] = effects(e, false, true);
            if (left?.id === "side_effect" || !changes.length) fail(x, "unknown effect");
            return `${changes.join("\n")}\n${run(rest, end)}`;
        }
        case "ifthenelse": {
            if (written) fail(x, "a condition in a function that changes a structure");
            if (current && isChoice(x.sub[0])) {
                // The second part of a condition only has effects if the first one doesn't decide.
                const [c, yes, no] = x.sub, [a, b] = c.sub;
                if (c.id === "not") return run([stops(a, no ?? { id: "nil" }, yes), ...rest], end);
                return run([c.id === "or" ? stops(a, yes, stops(b, yes, no)) : stops(a, stops(b, yes, no), no), ...rest], end);
            }
            if (whole && !current && !x.sub.slice(1, 3).some(leaves)) fail(x, "a condition for changes in a function without a state");
            const [before, condition] = effects(x.sub[0]), branches = x.sub.slice(1, 3).map(b => b ? [b] : []), head = before.map(l => l + "\n").join("");
            if (branches.length < 2) branches.push([]);
            const c = value(condition);
            // With a return in one of them, both go on with the rest.
            if (branches.some(b => b.some(y => leaves(y) || jumps(y)))) return `${head}if ${c} then\n${indented(run([...branches[0], ...rest], end))}\nelse\n${indented(run([...branches[1], ...rest], end))}`;
            return `${head}let s := if ${c} then\n${branches.map(b => indented(indented(run(b, () => "s")))).join("\n  else\n")}\n${run(rest, end)}`;
        }
        case "for": case "while": {
            if (!current) fail(x, "an unknown place for a loop");
            const [first, condition, next, body] = statementOf(x) === "for" ? x.sub : [null, x.sub[0], null, x.sub[1]];
            if (hasEffect(condition)) fail(x, "a condition with an effect");
            const step = next && next.id !== "nil" ? steps(next) : [], before = first && first.id !== "nil" ? run([first.id === "code" ? first : { id: "code", namedSub: { statement: { id: "expression" } }, sub: [first] }], () => "").trimEnd() + "\n" : "";
            const number = ++loops.count, breaks = jumps(body), returns = leaves(body), flags = [...returns ? ["(!s.returned)"] : [], ...breaks ? [`(!s.broken${number})`] : []], own = value(condition);
            if (breaks) used.State.set(`broken${number}`, "Bool");
            const more = flags.length ? `(${[...flags, own].join(" && ")})` : own;
            scope.depth++, scope.breaks.push(number);
            const text = indented(run([body, ...step], () => "s"));
            scope.depth--, scope.breaks.pop();
            loops.texts.push(`def more${number} (s : State) : Bool :=\n  ${more}`, `def step${number} ¶(fuel : Nat) (s : State) : State :=\n${text}`);
            const start = `${before}${breaks ? `let s := { s with broken${number} := false }\n` : ""}let s := loop fuel more${number} (step${number} §fuel) s\n`;
            return returns ? `${start}if s.returned then\n  s\nelse\n${indented(run(rest, end))}` : `${start}${run(rest, end)}`;
        }
        case "break": return current && scope.breaks.at(-1) ? `{ s with broken${scope.breaks.at(-1)} := true }` : fail(x, "a break");
        case "return": {
            const leaving = scope.depth ? [`returned := true`] : [];
            if (!(x.sub?.[0] && x.sub[0].id !== "nil")) return leaving.length ? `{ s with ${leaving} }` : "s";
            if (!current) return value(x.sub[0]);
            used.State.set("result", leanType(typeOf(x.sub[0])));
            const inside = x.sub[0].id === "typecast" && typeOf(x.sub[0].sub[0]).id === "bool" ? x.sub[0].sub[0] : null;
            if (inside && isChoice(inside)) return run([stops(inside, gives(1), gives(0))], end);
            const [first, now] = effects(x.sub[0], true);
            return [...first, `{ s with ${[`result := ${isMemory(typeOf(now)) ? placeOf(now, "pointer") : value(now)}`, ...leaving].join(", ")} }`].join("\n");
        }
        case "switch": {
            if (rest.some(r => r.id !== "nil") || leaves(x)) fail(x, "a switch that isn't the last statement");
            const cases = [];
            for (const y of x.sub[1].sub) {
                let inner = y;
                if (isCode(y, "switch_case")) {
                    cases.push({ of: y.namedSub.default ? null : value(y.sub[0]), all: [], ends: false });
                    inner = y.sub[1];
                    if (isCode(inner, "switch_case")) fail(y, "two cases at once");
                }
                if (cases.at(-1).ends) fail(y, "something behind a break");
                if (isCode(inner, "break")) cases.at(-1).ends = true;
                else cases.at(-1).all.push(inner);
            }
            if (cases.at(-1).of !== null || cases.slice(0, -1).some(c => !c.ends || c.of === null)) fail(x, "every case needs a break, and the last one has to be the default");
            // Another break would end the switch, not the loop around it.
            scope.breaks.push(null);
            const text = `let question := ${value(x.sub[0])}\n` + cases.map((c, i) => `${c.of === null ? "else" : `${i ? "else " : ""}if question == ${c.of} then`}\n${indented(run(c.all, end))}`).join("\n");
            scope.breaks.pop();
            return text;
        }
        }
        return fail(x, "unknown statement");
    };

    /** A function with loops, with all of its parameters and variables in the state */
    const wholes = new Map();
    const defineWhole = name => {
        if (wholes.has(name)) return;
        const symbol = ours(name, symbols[name]), caller = [current, used.State, loops, scope, written, views, touched];
        if (symbol?.value?.id !== "code") throw new Error(`${source}: there is no function ${name}`);
        if (whole) looked(symbol);
        loops = { count: 0, texts: [] };
        scope = { memory: false, given: false, depth: 0, breaks: [] };
        written = null;
        views = new Map(), touched = new Set();
        used.State = new Map();
        const own = parametersOf(name).map(p => {
            const full = p.namedSub["#identifier"].id, kind = isMemory(typeOf(p)) ? kindOfParameter(symbol.value, full) : undefined;
            if (kind) kinds.set(full, kind);
            if (kind === "view") views.set(full, new Set([`${full}*`]));
            declare(full, camel(p.namedSub["#base_name"].id), typeOfParameter(p, kind));
            return kind;
        });
        // An array to which a pointer in a structure points
        some(symbol.value, x => {
            for (const y of x.id === "struct" ? x.sub : isEffect(x, "assign") && isPointed(x.sub[0]) ? [x.sub[1]] : []) {
                const a = isPointed(y) && bare(y).id === "address_of" && bare(y).sub[0];
                if (a?.id === "index" && a.sub[0].id === "symbol" && !kinds.has(nameOf(a.sub[0]))) onlyBytes(typeOf(a.sub[0]).sub[0]), kinds.set(nameOf(a.sub[0]), ++blocks);
            }
        });
        current = name;
        const returns = leavesLoop(symbol.value), body = `${returns ? "let s := { s with returned := false }\n" : ""}${run([symbol.value], () => "s")}`;
        if (returns) used.State.set("returned", "Bool");
        if (scope.memory) used.State.set("memory", "Memory");
        if (scope.given) used.State.set("calls", "Nat");
        const filled = text => text.replaceAll("§", scope.given ? "others " : "").replaceAll("¶", scope.given ? "(others : Given) " : "");
        wholes.set(name, { kinds: own, signed: parametersOf(name).map(p => isMemory(typeOf(p)) && signedPlaces(symbol.value, p.namedSub["#identifier"].id) && !promised(name)), memory: scope.memory, given: scope.given, texts: [`/-! ${name}() -/\n\nnamespace ${title(name)}`, structure("State"), ...loops.texts.map(filled), filled(`def run ¶(fuel : Nat) (s : State) : State :=\n${indented(body)}`), `end ${title(name)}`] });
        const seen = [...views].find(([, roots]) => [...roots].some(p => [...touched].some(q => overlap(p.split(".")[0], q))));
        if (seen) throw new Error(`${source}: ${name}() changes what its pointer ${seen[0].split("::").pop()} shows`);
        [current, used.State, loops, scope, written, views, touched] = caller;
    };

    /** Whether a function changes something, and its text */
    const define = name => {
        if (done.has(name)) return done.get(name);
        const symbol = ours(name, symbols[name]), caller = current, callerScope = scope, signed = parametersOf(name).map(p => whole && isMemory(typeOf(p)) && signedPlaces(symbol.value, p.namedSub["#identifier"].id) && !promised(name));
        current = null;
        scope = { memory: false, given: false, depth: 0, breaks: [] };
        if (symbol?.value?.id !== "code") throw new Error(`${source}: there is no function ${name}`);
        if (whole) looked(symbol);
        const result = symbol.type.namedSub.return_type, changes = result.id === "empty", own = [], ways = [];
        done.set(name, { changes, kept: [] });
        for (const p of symbol.type.namedSub.parameters.sub ?? []) {
            const full = p.namedSub["#identifier"].id, short = camel(p.namedSub["#base_name"].id);
            // What only assertions look at can have any type.
            if (follow(typeOf(p)).id === "pointer" && follow(follow(typeOf(p)).sub[0]).id !== "struct" && !(isMemory(typeOf(p)) && looks(symbol.value, full))) {
                known.set(full, null);
                own.push(null);
                continue;
            }
            known.set(full, short);
            if (whole && isMemory(typeOf(p))) ways[own.length] = kindOfParameter(symbol.value, full, true), kinds.set(full, ways[own.length]);
            if (whole && isMemory(typeOf(p))) own.push(`(${short} : ${typeOfParameter(p, ways[own.length])})`);
            else if (isMemory(typeOf(p))) own.push(`(${short} : Nat → ${leanType(follow(typeOf(p)).sub[0])})`);
            else own.push(`(${short} : ${leanType(typeOf(p), follow(typeOf(p)).id === "pointer" ? nameOf(follow(typeOf(p)).sub[0]).replace(/^tag-/, "") : undefined)})`);
        }
        done.get(name).kept = own.map(Boolean);
        const target = isChanger(name) ? parametersOf(name).find(p => isStructure(typeOf(p))) : changes && (symbol.type.namedSub.parameters.sub ?? []).find(p => follow(typeOf(p)).id === "pointer" && follow(follow(typeOf(p)).sub[0]).id === "struct" && changesPlace(symbol.value, p.namedSub["#identifier"].id));
        const outer = written;
        written = target ? target.namedSub["#identifier"].id : null;
        const last = () => target ? scope.memory ? `(memory, ${known.get(written)})` : known.get(written) : "s", body = run([symbol.value], () => changes ? last() : fail(symbol.value, "a way without a return"));
        if (target && leaves(symbol.value)) fail(symbol.value, "a return from a function that changes a structure");
        written = outer;
        if (target) done.get(name).changes = null;
        if (whole && changes && !target) fail(symbol, "a function that changes something");
        const deep = scope.memory;
        if (scope.given || deep && !target) fail(symbol, "a function that needs a state");
        current = caller;
        scope = callerScope;
        const text = `/-- ${name}() -/\ndef ${camel(name)} ${[...(whole ? "" : "_any _s").split(" ").filter(Boolean).map((n, i) => `(${n.slice(1)} : ${["Any", "State"][i]})`), ...deep ? ["(memory : Memory)"] : [], ...own.filter(Boolean)].join(" ")} : ${deep ? "Memory × " : ""}${target ? leanType(follow(typeOf(target)).sub[0]) : changes ? "State" : leanType(result)} :=\n${indented(body)}`;
        // It stands behind the functions that it calls.
        done.delete(name);
        done.set(name, { changes: target ? null : changes, kept: own.map(Boolean), kinds: ways, signed, memory: deep, text });
        return done.get(name);
    };

    const wanted = Object.keys(symbols).filter(n => functions.test(n) && symbols[n].value?.id === "code").sort((a, b) => symbols[a].location.line - symbols[b].location.line);
    if (!wanted.length) throw new Error(`${source}: no function has such a name`);
    const structure = name => `structure ${name} where\n${[...used[name]].map(([field, type]) => `  ${field} : ${type}`).join("\n")}\n  deriving Inhabited`;
    wanted.forEach(whole ? defineWhole : define);
    const all = [...tables.values(), ...records.values(), ...constants.values(), ...whole ? [] : [structure("State"), structure("Any")], ...[...givens.values()].map(([gave]) => gave),
        ...givens.size ? [`/-- The functions that are only here with their types -/\nstructure Given where\n${[...givens.values()].map(([, type]) => type).join("\n")}`] : [], ...[...done.values()].map(d => d.text), ...[...wholes.values()].flatMap(w => w.texts)];
    return [target, [
        ...whole ? ["import Spec.Loop", .../\b(View|Pointer|Memory|Four|trailingZeros|rolled|atByte|partsOf)\b/.test(all.join("\n")) ? ["import Spec.Pointers"] : [], ""] : [], `/-! # What ${whole ? what : join("native/proofs/memory", what)} does`, "", `native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/`, "",
        "set_option linter.unusedVariables false", "", `namespace ${space}`, "",
        ...all.flatMap(t => [t, ""]), `end ${space}`, ""].join("\n")];
}

if (process.argv[1] === import.meta.filename) {
    let old = false;
    const unknown = names.find(name => !programs.some(({ target }) => target === `${name}.lean`));
    if (unknown) throw new Error(`No program has the name ${unknown}.`);
    for (const program of programs.filter(({ target }) => !names.length || names.some(name => target === `${name}.lean`))) {
        const [target, text] = translated(program), file = join(native, "proofs/Spec", target);
        if (options.write) writeFileSync(file, text);
        else if (!existsSync(file) || readFileSync(file, "utf8") !== text) {
            console.log(`Spec/${target} isn't what the C code says now (lean.mjs --write)`);
            old = true;
        }
    }
    process.exitCode = old ? 1 : 0;
}
