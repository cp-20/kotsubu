import { KotsubuError, codecError } from "./errors.mjs";
import { Source, counted, readInput } from "./engine/input.mjs";
import { modules } from "./engine/modules.mjs";
import { createOptimizer } from "./engine/optimizer.mjs";
import { accepted } from "./engine/accept.mjs";
import { asked, chosen, enough, fits, look, wrong } from "./engine/options.mjs";
import { pick } from "./engine/pick.mjs";
import { identify, mime } from "./engine/policy.mjs";
import { warmUp } from "./engine/warm-up.mjs";

const outputs = ["webp", "png", "jpeg", "baseline-jpeg", "avif"];

function invalid(message) {
    throw new KotsubuError("INVALID_OPTIONS", message);
}

/** The numbers that the engine takes for these options, or an error. The tests of the C functions use this, too. */
export function options(input = {}, operation, usual) {
    if (!input || typeof input !== "object" || Array.isArray(input))
        invalid("Expected an options object.");
    const problem = wrong(input);
    if (problem) invalid(problem);
    for (const key of Reflect.ownKeys(input)) {
        const size = key === "width" || key === "height" || key === "dpr" || key === "fit" || key === "position", known = size || key === "format" || key === "quality" || key === "accept" || key === "frame" || key === "effort" || key === "lossless" || key === "_";
        if (operation === "metadata" ? !size : operation === "placeholder" ? !size && key !== "frame" : operation === "warmUp" ? key !== "format" : !known)
            invalid("Unknown option: " + String(key));
    }
    const { width, height, dpr = 1, fit = "inside", position, frame, accept, format = usual, quality = "auto", lossless } = input;
    for (const n of [width, height]) {
        if (n !== undefined && (!Number.isInteger(n) || n < 1 || n > 8192))
            invalid("Width and height must be integers from 1 to 8192.");
    }
    if (!(typeof dpr === "number" && dpr >= 1 && dpr <= 4))
        invalid("The option dpr must be a number from 1 to 4.");
    if (fit !== "inside" && fit !== "cover")
        invalid('The option fit must be "inside" or "cover".');
    const covers = fit === "cover";
    if (covers && !(width && height))
        invalid('With fit: "cover", the picture needs a width and a height.');
    if (covers && format === "svg")
        invalid('A drawing stays whole, so fit: "cover" needs another format than "svg".');
    const { x = 0.5, y = 0.5, ...others } = position ?? {};
    if (position !== undefined && (!covers || !position || typeof position !== "object" || Object.keys(others).length || ![x, y].every(n => typeof n === "number" && n >= 0 && n <= 1)))
        invalid('The option position is { x, y } with numbers from 0 to 1, and only for fit: "cover".');
    // No side is longer than this, so the screen counts as less dense then.
    // The shape for "cover" has to stay, so both sides get as many pixels then.
    const most = covers ? Math.min(dpr, 8192 / width, 8192 / height) : dpr;
    const [across, down] = [width, height].map(n => Math.min(8192, Math.round((n ?? 0) * most)));
    const dense = width || height ? Math.min(dpr, Math.max(width ? across / width : 0, height ? down / height : 0)) : dpr;
    const auto = quality === "auto";
    if (!auto && (!Number.isInteger(quality) || quality < 1 || quality > 100))
        invalid('Quality must be an integer from 1 to 100, or "auto".');
    if (frame !== undefined && !(Number.isSafeInteger(frame) && frame >= 0))
        invalid("The option frame must be an integer from 0.");
    if (format === "auto")
        invalid('There is no format "auto". Use the option accept without a format: the Accept header of a request, or a list of formats.');
    const automatic = accept !== undefined;
    if (automatic && input.format !== undefined)
        invalid("Use either format or accept: with accept, Kotsubu picks the format.");
    if (!automatic && !outputs.includes(format) && !(operation === "optimize" && format === "svg"))
        invalid("Unsupported output format.");
    const choice = asked(input), ways = chosen(choice);
    if (ways < 0) invalid("Unknown choices for the C functions.");
    if (!automatic && !fits(format, choice.lossless))
        invalid(`The option lossless makes no sense for ${format}. It's for WebP and PNG files.`);
    // With accept, the quality is about a WebP file, see pick.mjs.
    // Errors are harder to see on a dense screen, so a picture needs less quality there.
    const all = { width: across, height: down, ...covers && { place: [x, y].map(n => Math.round(65536 * n)) }, ...auto && dense > 1 && { dense }, ...frame !== undefined && { frame }, format: automatic ? "auto" : format, quality: auto ? enough[automatic ? "webp" : format] ?? 90 : quality, ways: auto ? ways | look : ways };
    return automatic ? { ...all, lossless, formats: accepted(accept) } : all;
}

// What these factories can do if the common module has all of its parts, as that of the Go package does
const formatsOf = ({ avif, avifRead }) => ({
    reads: new Set(Object.keys(mime).filter(format => format !== "avif" || avifRead)),
    writes: new Set(outputs.filter(format => format !== "avif" || avif)),
});

// For those that few Workers need, such as placeholder.mjs: what runs behind convert(). So they are only in the Workers that import them.
const behind = new WeakMap();
export const runOf = ({ convert }) => behind.get(convert);

/** The factories make instances of modules, and the sets have the formats that these modules read and write. `steps`: see steps.mjs. */
export function createAPI(factories, { reads, writes, steps } = {}) {
    if (!reads) ({ reads, writes } = formatsOf(factories));
    const pool = modules(factories);
    const processImage = createOptimizer(pool, writes, { steps });
    // The format of a result unless the call says another one
    const usual = ["webp", "avif", "jpeg", "png"].find(format => writes.has(format)) ?? "webp";
    const missing = (what, part) => new KotsubuError("UNSUPPORTED_FORMAT", `${what} needs ${part}, or the full kotsubu entry point.`);
    async function run(input, settings, operation, draws) {
        let p = options(settings, operation, usual);
        if (p.formats) p = pick(p, { writes, usual });
        if (draws) p = draws.settings(p);
        if (p.lossless === true && p.format === "jpeg") invalid("JPEG files can't have exact pixels, and accept leaves no other format.");
        // The metadata comes from a small picture in any format.
        if (operation === "metadata" ? !writes.size : p.format !== "svg" && !(p.formats && writes.size) && !writes.has(p.format))
            throw missing("This output", "kotsubu/write/" + p.format.replace("baseline-", ""));
        // A large source can become a picture while it comes. Then only its start is here.
        const opens = (start, size) => reads.has(identify(start)) ? processImage.opens(identify(start), p, operation, size) : undefined;
        let data = await readInput(input, { opens });
        if (data.head && !opens(data.head, Math.max(data.size, data.head.length))) data = await data.all();
        const kind = identify(data.head ?? data);
        if (!kind) throw new KotsubuError("UNSUPPORTED_FORMAT", "Unrecognized image format.");
        if (kind === "heic") throw new KotsubuError("UNSUPPORTED_FORMAT", "HEIC isn't supported. Make a JPEG file of the photo first.");
        if (!reads.has(kind)) throw missing("This input", "kotsubu/read/" + kind);
        if (p.format === "svg" && kind !== "svg")
            throw new KotsubuError("UNSUPPORTED_CONVERSION", "Only SVG input can produce SVG.");

        const result = await processImage(data, kind, p, operation, draws);
        if (result.status) throw codecError(result);
        const { width, height, frames } = result;
        if (draws) return { dataURL: result.dataURL, width, height, color: result.color };
        if (operation === "metadata") {
            if (!width || !height || !frames) throw codecError({ status: 422 });
            return {
                format: kind, contentType: mime[kind], byteLength: data.byteLength,
                width, height, frames,
                originalWidth: result.originalWidth, originalHeight: result.originalHeight,
            };
        }
        if (!result.data?.length || !mime[result.kind]) throw codecError({ status: 500 });
        const format = result.kind;
        const contentType = mime[format];
        if (result.path === "source")
            return { action: "original", data: new Uint8Array(data), format, contentType };
        if (result.path === "vector")
            return { action: "svg", data: result.data, format, contentType };
        if (result.path === "repacked")
            return { action: "repacked", data: result.data, format, contentType, width, height, frames };
        return { action: "encoded", data: result.data, format, contentType, width, height, frames };
    }
    // Whoever has a Source counts already.
    const start = (input, options, operation, draws) => input instanceof Source ? run(input, options, operation, draws) : counted(() => run(input, options, operation, draws)), convert = (input, options) => start(input, options, "convert");
    async function prepare(settings) {
        const { format } = options(settings, "warmUp", usual);
        if (format !== usual && !writes.has(format)) throw missing("This output", "kotsubu/write/" + format.replace("baseline-", ""));
        await warmUp(convert, { reads, writes, usual, format });
    }
    behind.set(convert, start);
    return {
        convert,
        optimize: (input, options) => start(input, options, "optimize"),
        metadata: (input, options) => start(input, options, "metadata"),
        warmUp: prepare,
    };
}
