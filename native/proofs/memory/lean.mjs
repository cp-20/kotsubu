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
// - Each one has a `State` of its own with its parameters and variables, in a namespace. An array without a value can have any.
// - A loop repeats its step up to `fuel` times (Loop.lean). The proofs of the same functions show that each loop ends, so what
//   is true for all numbers from some one on is true for the C code.
// - Parameters that point to numbers are different arrays, as their promises say with object().
// Assertions are left out: CBMC proves them. An operation that isn't in this file stops it.
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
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
    { source: "gif-reader.c gif.c", target: "GifFollowed.lean", space: "Kotsubu.Spec.GifPlaces.Followed", what: "gif.h and gif-canvas.h", functions: /^(gif_says_(start|block|more|last|drawn|counts)|walk_(file|begin|scan_block|block|part|end|end_image|end_extension|scan|plays|has)|seen_(begin|index|image))$/ },
    { source: "gif.c", target: "FramesFollowed.lean", space: "Kotsubu.Spec.Frames.Followed", what: "../../frame-sum.h", functions: /^count_frame$/ },
    { source: "gif-reader.c", target: "LzwFollowed.lean", space: "Kotsubu.Spec.Places.Followed", what: "lzw.h", functions: /^lzw_says(_(begin|color|block|end|gone|code))?$/ },
    { source: "proofs/memory/png-says.h", uses: "all", target: "PngFollowed.lean", space: "Kotsubu.Spec.Png.Followed", what: "png-says.h", functions: /^png_says_/ },
    { source: "proofs/memory/png-info.h", uses: "all", target: "PngInfoFollowed.lean", space: "Kotsubu.Spec.Png.InfoFollowed", what: "png-info.h", functions: /^png_info_/ },
    { source: "exif.c", target: "ExifFollowed.lean", space: "Kotsubu.Spec.ExifFollowed", what: "exif-says.h", functions: /^exif_says_/ },
    { source: "proofs/memory/png-row.h", uses: "all", target: "PngRowFollowed.lean", space: "Kotsubu.Spec.Png.RowFollowed", what: "png-row.h", functions: /^png_row_/ },
    { source: "vp8l-codes.h", knows: "KNOWS_CODES", uses: ["says_begin", "says_number"], target: "Vp8lFollowed.lean", space: "Kotsubu.Spec.Vp8l.Followed", what: "vp8l-lengths.h", functions: /^says_(length|start|begin|number)$/ },
    { source: "jpeg-scan.c", target: "JpegScanFollowed.lean", space: "Kotsubu.Spec.Jpeg.ScanFollowed", what: "jpeg-scan.h", functions: /^jpeg_says_(run|end|segment)$/ },
    { source: "proofs/memory/jpeg-waves.h", knows: "KNOWS_WAVES", uses: ["jpeg_says_level", "jpeg_says_place"], target: "JpegWavesFollowed.lean", space: "Kotsubu.Spec.Jpeg.WavesFollowed", what: "jpeg-waves.h", functions: /^jpeg_says_(level|place)$/ },
    { source: "webp-file.c", target: "WebpFollowed.lean", space: "Kotsubu.Spec.Webp.Followed", what: "webp-walk.h", functions: /^webp_says_/ },
    { source: "apng.c", target: "ApngFollowed.lean", space: "Kotsubu.Spec.Png.FramesFollowed", what: "apng-walk.h", functions: /^apng_says_/ },
    { source: "proofs/memory/vp8l-steps.h", uses: "all", target: "Vp8lStepsFollowed.lean", space: "Kotsubu.Spec.Vp8l.StepsFollowed", what: "vp8l-steps.h", functions: /^steps_/ },
    { source: "vp8l-writer.c", whole: true, target: "WriterLengthsFollowed.lean", space: "Kotsubu.Spec.Writer.Followed", what: "native/vp8l-writer.c", functions: /^make_lengths$/ },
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
        execFileSync("goto-cc", ["-E", "-Werror", ...whole ? [] : ["-DCBMC"], "-DNDEBUG", "-DPRODUCTS", "-std=gnu11", "-include", join(here, "wasm32.h"), "-I", here, "-I", native, file, "-o", out]);
        return parsed(execFileSync("cbmc", ["--show-symbol-table", "--json-ui", out], { maxBuffer: Infinity })).find(x => x.symbolTable).symbolTable;
    } finally {
        rmSync(folder, { recursive: true });
    }
}

const statementOf = x => x.namedSub?.statement?.id, typeOf = x => x.namedSub.type, nameOf = x => x.namedSub.identifier.id, tagOf = type => type.id === "struct_tag" && nameOf(type);
const isCode = (x, statement) => x?.id === "code" && statementOf(x) === statement, isEffect = (x, statement) => x?.id === "side_effect" && statementOf(x) === statement;
const operations = { shl: (a, b) => a << b, lshr: (a, b) => a >> b, "+": (a, b) => a + b, "*": (a, b) => a * b, bitor: (a, b) => a | b, bitand: (a, b) => a & b, bitnot: null };
const camel = name => name.replace(/_+(\w)/g, (_, c) => c.toUpperCase()).replace(/^(at|by|do|end|from|fun|have|if|in|let|match|open|section|show|then|variable|where|with)$/, "«$1»"), title = name => camel(name).replace(/^./, c => c.toUpperCase());
const indented = text => text.split("\n").map(l => "  " + l).join("\n");

/** The name of the Lean file for a program, and its text */
export function translated(program) {
    const { source, target, space, what, functions, whole = false, memberArrays = false } = program, symbols = program.symbols ?? Object.assign({}, ...source.split(" ").map(s => symbolsOf(s, program))), used = { State: new Map(), Any: new Map() }, tables = new Map(), constants = new Map(), records = new Map(), names = new Map(), done = new Map();
    const fail = (x, why) => { throw new Error(`${source}: ${why}: ${JSON.stringify(x).slice(0, 400)}`); };
    const follow = type => {
        while (/^(struct|union|c_enum)_tag$|^symbol_type$/.test(type.id)) type = symbols[nameOf(type)].type;
        return type;
    };
    const width = type => Number(type.namedSub.width.id), isSigned = type => type.id === "signedbv" || type.id === "c_enum";

    /** The type in Lean. A structure has its name in C, or that of the first variable, parameter or member with it. */
    const leanType = (type, name) => {
        const t = follow(type), tag = tagOf(type);
        if (!name && names.has(tag)) return names.get(tag);
        if (isSigned(t)) return "Int";
        if (t.id === "unsignedbv") return "Nat";
        if (t.id === "bool" || t.id === "c_bool") return "Bool";
        if (t.id === "array") return `(Nat → ${leanType(t.sub[0], name)})`;
        if (t.id === "pointer") return leanType(t.sub[0], name);
        if (t.id !== "struct") fail(t, "unknown type");
        const parts = members(t).map(([c]) => c);
        const own = type.namedSub["#typedef"]?.id ?? title(name), text = `structure ${own} where\n` + parts.map(c => `  ${camel(c.namedSub.name.id)} : ${leanType(typeOf(c), names.has(tagOf(typeOf(c))) ? undefined : c.namedSub.name.id)}`).join("\n") +
            (memberArrays ? "\n  deriving Inhabited" : "\n  deriving Repr, DecidableEq, Inhabited");
        if (records.has(own) && records.get(own) !== text) fail(t, "two structures with the same name");
        records.set(own, text);
        if (tag && !names.has(tag)) names.set(tag, own);
        return own;
    };
    /** The members of a structure that are in Lean, with their numbers in C */
    const members = type => type.namedSub.components.sub.map((c, i) => [c, i]).filter(([c]) => {
        const kind = follow(typeOf(c)).id;
        return kind !== "pointer" && (memberArrays || kind !== "array") && c.namedSub.name.id[0] !== "$";
    });
    const isMemory = type => follow(type).id === "pointer" && ["signedbv", "unsignedbv"].includes(follow(follow(type).sub[0]).id);
    /** Whether something other than an assertion looks at this parameter */
    const looks = (x, name) => !!x && typeof x === "object" && !(isEffect(x, "function_call") && /^__CPROVER_(assert|assume)$/.test(x.sub[0].namedSub?.identifier?.id)) &&
        (x.id === "symbol" && nameOf(x) === name || (x.sub ?? []).some(y => looks(y, name)));

    let current = null; // the function with loops that this is about
    let loops = { count: 0, texts: [] }; // Each condition and each step has a name, in the order of the C code. That makes proofs much shorter.
    const known = new Map(); // the names of parameters and local variables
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
        const parts = x.id in operations && x.sub.map(constant);
        if (!parts || parts.includes(null) || x.id === "lshr" && parts[0] < 0n) return null;
        const all = x.id === "bitnot" ? ~parts[0] : parts.reduce(operations[x.id]);
        // A signed number that doesn't fit is left to CBMC, which refuses it.
        return typeOf(x).id === "signedbv" && fitting(all) !== all ? null : fitting(all);
    };

    /** An expression without effects */
    const value = x => {
        const n = constant(x), type = x.namedSub?.type && follow(typeOf(x)), [a, b, c] = x.sub ?? [];
        if (n !== null) return n < 0n ? `(${n})` : `${n}`;
        const signed = type && isSigned(type), size = !signed && type?.id === "unsignedbv" && `2 ^ ${width(type)}`, all = join => `(${x.sub.map(value).join(` ${join} `)})`;
        const rest = text => size ? `(${text} % ${size})` : text, count = () => isSigned(follow(typeOf(b))) ? `${value(b)}.toNat`.replace(/^(\d+)\.toNat$/, "$1") : value(b);
        switch (x.id) {
        case "symbol": return variable(x);
        case "member": return `${value(a)}.${camel(x.namedSub.component_name.id)}`;
        case "dereference": {
            if (!isMemory(typeOf(a))) return value(a);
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
        case "index": return isTable(a) ? `${value(a)}[${natural(b)}]!` : `(${value(a)} ${natural(b)})`;
        case "typecast": return converted(a, type, x);
        case "if": return `((if ${value(a)} then ${value(b)} else ${value(c)}) : ${leanType(type.id === "struct" ? typeOf(x) : type)})`;
        case "=": return `(${value(a)} == ${value(b)})`;
        case "notequal": return `(${value(a)} != ${value(b)})`;
        case "<": case ">": case "<=": case ">=": return `(decide (${value(a)} ${{ "<=": "≤", ">=": "≥" }[x.id] ?? x.id} ${value(b)}))`;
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
        case "shl": return signed ? `(${value(a)} * 2 ^ ${count()})` : rest(`(${value(a)} <<< ${count()})`);
        case "lshr": case "ashr": return `(${value(a)} >>> ${count()})`;
        // The bits of a signed number are those of the unsigned one modulo the same power of two.
        case "bitand": case "bitor": return signed ? converted(unsigned(x, width(type)), type, x) : all({ bitand: "&&&", bitor: "|||" }[x.id]);
        case "bitnot": return signed ? fail(x, "bits of a signed number") : `(${size} - 1 - ${value(a)})`;
        case "side_effect": if (isEffect(x, "function_call")) return called(x, false);
        // The value of x++ from before
        }
        if (x.id === "before") return x.name;
        if (whole && x.id === "count_leading_zeros") return `(${width(typeOf(a)) - 1} - Nat.log2 ${value(a)} : Int)`;
        return fail(x, "unknown expression");
    };
    const mentions = (x, name) => !!x && typeof x === "object" && (x.id === "symbol" && nameOf(x) === name || (x.sub ?? []).some(y => mentions(y, name)));
    const arrayOf = x => x.id === "index" || x.id === "member" || x.id === "typecast" ? arrayOf(x.sub[0]) : x.id === "dereference" ? arrayOf(x.sub[0]) : x.id === "+" ? arrayOf(x.sub[0]) : x.id === "symbol" ? nameOf(x) : fail(x, "unknown place");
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
        if (from.id === "pointer" && to.id === "pointer") return value(x);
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
        return `(${[camel(name), ...whole ? [] : ["any", "s"], ...values.filter((_, i) => done.get(name).kept[i]).map(value)].join(" ")})`;
    };

    /** The parameter of the current function that points to the only structure which it changes, if there is one */
    let written = null;
    const changesPlace = (x, name) => !!x && typeof x === "object" && ((x.id === "side_effect" && /^(assign|(pre|post)(in|de)crement)/.test(statementOf(x)) && rootOf(x.sub[0]) === name) || (x.sub ?? []).some(y => changesPlace(y, name)));
    const rootOf = x => x.id === "member" || x.id === "index" ? rootOf(x.sub[0]) : x.id === "dereference" && x.sub[0].id === "symbol" ? nameOf(x.sub[0]) : null;

    /** Functions that get a state of their own: those with loops, and those that change what a parameter points to */
    const hasLoop = x => !!x && typeof x === "object" && (isCode(x, "for") || isCode(x, "while") || (x.sub ?? []).some(hasLoop));
    const isWhole = name => whole && symbols[name]?.value?.id === "code" && (symbols[name].type.namedSub.return_type.id === "empty" || hasLoop(symbols[name].value));
    /** A call of one of them in another one. A field has its state, with any values before the first call. */
    const inner = x => {
        const [f, { sub: values = [] }] = x.sub, name = nameOf(f), field = camel(name), own = title(name), parameters = symbols[name].type.namedSub.parameters.sub ?? [];
        defineWhole(name);
        used.State.set(field, `${own}.State`);
        const before = parameters.map((p, i) => `${camel(p.namedSub["#base_name"].id)} := ${value(values[i])}`);
        const lines = [`let s := { s with ${field} := ${own}.run fuel { s.${field} with ${before.join(", ")} } }`];
        parameters.forEach((p, i) => {
            if (!isMemory(typeOf(p)) || isConstant(follow(typeOf(p)).sub[0])) return;
            const to = value(values[i]);
            if (!/^s\.[\w«»]+$/.test(to)) fail(values[i], "unknown place");
            lines.push(`let s := { s with ${to.slice(2)} := s.${field}.${camel(p.namedSub["#base_name"].id)} }`);
        });
        return [lines, { id: "before", name: `s.${field}.result`, root: name, namedSub: { type: typeOf(x) } }];
    };

    /** The next state after an assignment to this place */
    const where = place;
    const changed = (place, text) => {
        const path = [];
        let whole = place;
        if (written) {
            for (; whole.id === "member"; whole = whole.sub[0]) path.unshift(camel(whole.namedSub.component_name.id));
            if (!(whole.id === "dereference" && whole.sub[0].id === "symbol" && nameOf(whole.sub[0]) === written)) fail(place, "a second place that changes");
            const own = known.get(written);
            return `let ${own} := ${path.length ? `{ ${own} with ${path.join(".")} := ${text} }` : text}`;
        }
        if (current && place.id === "dereference" && isMemory(typeOf(place.sub[0]))) {
            const [start, places] = where(place.sub[0]);
            if (!/^s\.[\w«»]+$/.test(start)) return fail(place, "unknown place");
            const at = places.length > 1 ? `(${places.join(" + ")})` : places[0] ?? "0";
            return `let s := { s with ${start.slice(2)} := fun «array index» => if «array index» = ${at} then ${text} else ${start} «array index» }`;
        }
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
    const findBefore = x => x?.id === "before" ? x.root : (x?.sub ?? []).map(findBefore).find(Boolean);
    const effects = (x, inside = false) => {
        if (current && isEffect(x, "function_call") && isWhole(nameOf(x.sub[0]))) return inner(x);
        if (isEffect(x, "assign")) {
            // a = b = 0
            const inner = effects(x.sub[1]);
            if (!inner[1]) fail(x, "nothing to assign");
            const [first, to] = current ? effects(x.sub[0]) : [[], x.sub[0]];
            if (first.length && inner[0].length) fail(x, "effects on both sides");
            return [[...inner[0], ...first, changed(to, value(inner[1]))], to];
        }
        const operation = { assign_bitor: "bitor", "assign+": "+", "assign-": "-" }[x.id === "side_effect" ? statementOf(x) : ""];
        if (operation) return [[changed(x.sub[0], value({ id: operation, namedSub: { type: typeOf(x.sub[0]) }, sub: x.sub }))], x.sub[0]];
        const step = { preincrement: "+", postincrement: "+", predecrement: "-", postdecrement: "-" }[x.id === "side_effect" ? statementOf(x) : ""];
        if (step) {
            const type = typeOf(x.sub[0]), one = { id: "constant", namedSub: { type, value: { id: "1" } } };
            const next = changed(x.sub[0], value({ id: step, namedSub: { type }, sub: [x.sub[0], one] }));
            if (statementOf(x).startsWith("pre")) return [[next], x.sub[0]];
            return current && inside ? [[`let before := ${value(x.sub[0])}`, next], { id: "before", name: "before", root: arrayOf(x.sub[0]), namedSub: { type } }] : [[next], null];
        }
        if (!x.sub?.length || x.id === "side_effect") return [[], x];
        if (current) {
            // One effect somewhere in an expression, whose other parts don't look at what it changes
            const all = x.sub.map(y => hasEffect(y) ? effects(y, true) : [[], y]), some = all.filter(([lines]) => lines.length);
            if (!some.length) return [[], x];
            if (some.length > 1 || ["and", "or", "if"].includes(x.id) || some[0][1].id !== "before" && !x.sub.some(y => y.id === "before") && !findBefore(some[0][1])) fail(x, "an effect in the middle of an expression");
            const root = findBefore(some[0][1]);
            if (all.some(([lines, y]) => !lines.length && mentions(y, root))) fail(x, "a value from before and after a change");
            return [some[0][0], { ...x, sub: all.map(([, y]) => y) }];
        }
        const [first, ...others] = x.sub, [before, now] = effects(first);
        if (now === null || others.some(o => effects(o)[0].length)) fail(x, "an effect in the middle of an expression");
        return [before, before.length ? { ...x, sub: [now, ...others] } : x];
    };

    const hasEffect = x => x && typeof x === "object" && (x.id === "side_effect" && !(isEffect(x, "function_call") && !isWhole(nameOf(x.sub[0]))) || (x.sub ?? []).some(hasEffect));
    const leaves = x => x && typeof x === "object" && (isCode(x, "return") || (x.sub ?? []).some(leaves));

    /** Whether the loop around this can end in the middle of a step */
    const jumps = x => !!x && typeof x === "object" && (isCode(x, "break") || isCode(x, "continue") || isCode(x, "goto") || (x.sub ?? []).some(jumps));
    const steps = x => x.id === "comma" ? x.sub.flatMap(steps) : [{ id: "code", namedSub: { statement: { id: "expression" } }, sub: [x] }];
    /** A variable of a whole function. Two with the same name need the same type. */
    const declare = (full, short, type) => {
        if (used.State.has(short) && used.State.get(short) !== type) throw new Error(`${source}: two variables ${short} with different types`);
        // f::1::2::i is inside of f::1, so it would hide f::1::i.
        const scope = name => name.slice(0, name.lastIndexOf("::") + 2), others = [...known].filter(([name, own]) => name !== full && own === `s.${short}` && name.split("::")[0] === full.split("::")[0]);
        if (others.some(([name]) => scope(name).startsWith(scope(full)) || scope(full).startsWith(scope(name)))) throw new Error(`${source}: a variable ${short} hides another one`);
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
                declare(nameOf(place), camel(name), leanType(typeOf(place)));
                if (!first) return run(rest, end);
                const zeros = first.id === "array" && first.sub.every(y => constant(y) === 0n) || first.id === "array_of" && constant(first.sub[0]) === 0n;
                if (first.id.startsWith("array") && !zeros) fail(x, "an array with other values than zeros");
                const [lines, now] = zeros ? [[], null] : effects(first, true);
                return `${[...lines, `let s := { s with ${camel(name)} := ${zeros ? "fun _ => 0" : value(now)} }`].join("\n")}\n${run(rest, end)}`;
            }
            if (!first) fail(x, "a variable without a value");
            const text = `let ${camel(name)} : ${leanType(typeOf(place))} := ${value(first)}`;
            known.set(nameOf(place), camel(name));
            return `${text}\n${run(rest, end)}`;
        }
        case "expression": {
            const [e] = x.sub;
            if (e.id === "typecast" || e.id === "symbol") return hasEffect(e) ? fail(x, "unknown effect") : run(rest, end); // (void) x
            if (current && isEffect(e, "function_call") && isWhole(nameOf(e.sub[0]))) return `${inner(e)[0].join("\n")}\n${run(rest, end)}`;
            if (isEffect(e, "function_call")) {
                if (written && !/^__CPROVER/.test(nameOf(e.sub[0]))) fail(x, "a call between changes of a structure");
                if (/^__CPROVER_(assert|assume)$/.test(nameOf(e.sub[0]))) return hasEffect(e.sub[1]) ? fail(x, "unknown effect") : run(rest, end);
                return `let s := ${called(e, true)}\n${run(rest, end)}`;
            }
            const [changes, left] = effects(e);
            if (left?.id === "side_effect" || !changes.length) fail(x, "unknown effect");
            return `${changes.join("\n")}\n${run(rest, end)}`;
        }
        case "ifthenelse": {
            if (written) fail(x, "a condition in a function that changes a structure");
            const [before, condition] = effects(x.sub[0]), branches = x.sub.slice(1, 3).map(b => b ? [b] : []), head = before.map(l => l + "\n").join("");
            if (branches.length < 2) branches.push([]);
            const c = value(condition);
            // With a return in one of them, both go on with the rest.
            if (branches.some(b => b.some(leaves))) return `${head}if ${c} then\n${indented(run([...branches[0], ...rest], end))}\nelse\n${indented(run([...branches[1], ...rest], end))}`;
            return `${head}let s := if ${c} then\n${branches.map(b => indented(indented(run(b, () => "s")))).join("\n  else\n")}\n${run(rest, end)}`;
        }
        case "for": case "while": {
            if (!current) fail(x, "an unknown place for a loop");
            const [first, condition, next, body] = statementOf(x) === "for" ? x.sub : [null, x.sub[0], null, x.sub[1]];
            if (leaves(body) || jumps(body) || hasEffect(condition)) fail(x, "a loop that ends somewhere else");
            const step = next && next.id !== "nil" ? steps(next) : [], before = first && first.id !== "nil" ? run([first.id === "code" ? first : { id: "code", namedSub: { statement: { id: "expression" } }, sub: [first] }], () => "").trimEnd() + "\n" : "";
            const number = ++loops.count, more = value(condition), text = indented(run([body, ...step], () => "s"));
            loops.texts.push(`def more${number} (s : State) : Bool :=\n  ${more}`, `def step${number} (fuel : Nat) (s : State) : State :=\n${text}`);
            return `${before}let s := loop fuel more${number} (step${number} fuel) s\n${run(rest, end)}`;
        }
        case "return": {
            if (!(x.sub?.[0] && x.sub[0].id !== "nil")) return "s";
            if (!current) return value(x.sub[0]);
            used.State.set("result", leanType(typeOf(x.sub[0])));
            return `{ s with result := ${value(x.sub[0])} }`;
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
            return `let question := ${value(x.sub[0])}\n` + cases.map((c, i) => `${c.of === null ? "else" : `${i ? "else " : ""}if question == ${c.of} then`}\n${indented(run(c.all, end))}`).join("\n");
        }
        }
        return fail(x, "unknown statement");
    };

    /** A function with loops, with all of its parameters and variables in the state */
    const wholes = new Map();
    const defineWhole = name => {
        if (wholes.has(name)) return;
        const symbol = symbols[name], caller = [current, used.State, loops];
        loops = { count: 0, texts: [] };
        if (symbol?.value?.id !== "code") throw new Error(`${source}: there is no function ${name}`);
        used.State = new Map();
        for (const p of symbol.type.namedSub.parameters.sub ?? []) {
            const type = typeOf(p), short = camel(p.namedSub["#base_name"].id);
            declare(p.namedSub["#identifier"].id, short, isMemory(type) ? `Nat → ${leanType(follow(type).sub[0])}` : leanType(type));
        }
        current = name;
        const body = run([symbol.value], () => "s");
        wholes.set(name, [`/-! ${name}() -/\n\nnamespace ${title(name)}`, structure("State"), ...loops.texts, `def run (fuel : Nat) (s : State) : State :=\n${indented(body)}`, `end ${title(name)}`]);
        [current, used.State, loops] = caller;
    };

    /** Whether a function changes something, and its text */
    const define = name => {
        if (done.has(name)) return done.get(name);
        const symbol = symbols[name], caller = current;
        current = null;
        if (symbol?.value?.id !== "code") throw new Error(`${source}: there is no function ${name}`);
        const result = symbol.type.namedSub.return_type, changes = result.id === "empty", own = [];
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
            if (isMemory(typeOf(p))) own.push(`(${short} : Nat → ${leanType(follow(typeOf(p)).sub[0])})`);
            else own.push(`(${short} : ${leanType(typeOf(p), follow(typeOf(p)).id === "pointer" ? nameOf(follow(typeOf(p)).sub[0]).replace(/^tag-/, "") : undefined)})`);
        }
        done.get(name).kept = own.map(Boolean);
        const target = changes && (symbol.type.namedSub.parameters.sub ?? []).find(p => follow(typeOf(p)).id === "pointer" && follow(follow(typeOf(p)).sub[0]).id === "struct" && changesPlace(symbol.value, p.namedSub["#identifier"].id));
        const outer = written;
        written = target ? target.namedSub["#identifier"].id : null;
        const last = target ? known.get(written) : "s", body = run([symbol.value], () => changes ? last : fail(symbol.value, "a way without a return"));
        if (target && leaves(symbol.value)) fail(symbol.value, "a return from a function that changes a structure");
        written = outer;
        if (target) done.get(name).changes = null;
        if (whole && (changes || symbol.isStaticLifetime)) fail(symbol, "a function that changes something");
        current = caller;
        const text = `/-- ${name}() -/\ndef ${camel(name)} ${[...(whole ? "" : "_any _s").split(" ").filter(Boolean).map((n, i) => `(${n.slice(1)} : ${["Any", "State"][i]})`), ...own.filter(Boolean)].join(" ")} : ${target ? leanType(follow(typeOf(target)).sub[0]) : changes ? "State" : leanType(result)} :=\n${indented(body)}`;
        // It stands behind the functions that it calls.
        done.delete(name);
        done.set(name, { changes: target ? null : changes, kept: own.map(Boolean), text });
        return done.get(name);
    };

    const wanted = Object.keys(symbols).filter(n => functions.test(n) && symbols[n].value?.id === "code").sort((a, b) => symbols[a].location.line - symbols[b].location.line);
    if (!wanted.length) throw new Error(`${source}: no function has such a name`);
    const structure = name => `structure ${name} where\n${[...used[name]].map(([field, type]) => `  ${field} : ${type}`).join("\n")}\n  deriving Inhabited`;
    wanted.forEach(whole ? defineWhole : define);
    return [target, [
        ...whole ? ["import Spec.Loop", ""] : [], `/-! # What ${whole ? what : join("native/proofs/memory", what)} does`, "", `native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/`, "",
        "set_option linter.unusedVariables false", "", `namespace ${space}`, "",
        ...[...tables.values(), ...records.values(), ...constants.values(), ...whole ? [] : [structure("State"), structure("Any")], ...[...done.values()].map(d => d.text), ...[...wholes.values()].flat()].flatMap(t => [t, ""]), `end ${space}`, ""].join("\n")];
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
