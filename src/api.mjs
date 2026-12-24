import { KotsubuError, codecError } from "./errors.mjs";
import { readInput } from "./engine/input.mjs";
import { modules } from "./engine/modules.mjs";
import { createOptimizer } from "./engine/optimizer.mjs";
import { identify, mime } from "./engine/policy.mjs";
import { samples } from "./engine/samples.mjs";

const outputs = ["webp", "png", "jpeg", "baseline-jpeg", "avif"];
// AVIF and HEIC need modules that the lite entry doesn't have.
const common = new Set(["jpeg", "png", "gif", "webp", "tiff", "bmp", "svg"]);

function invalid(message) {
    throw new KotsubuError("INVALID_OPTIONS", message);
}

function options(input = {}, operation) {
    if (!input || typeof input !== "object" || Array.isArray(input))
        invalid("Expected an options object.");
    for (const key of Object.keys(input)) {
        if (key !== "width" && key !== "height" &&
            (operation === "metadata" || (key !== "format" && key !== "quality")))
            invalid("Unknown option: " + key);
    }
    const { width, height, format = "webp", quality = 90 } = input;
    for (const n of [width, height]) {
        if (n !== undefined && (!Number.isInteger(n) || n < 1 || n > 8192))
            invalid("Width and height must be integers from 1 to 8192.");
    }
    if (!Number.isInteger(quality) || quality < 1 || quality > 100)
        invalid("Quality must be an integer from 1 to 100.");
    if (!outputs.includes(format) && !(operation === "optimize" && format === "svg"))
        invalid("Unsupported output format.");
    return { width: width ?? 0, height: height ?? 0, format, quality };
}

export function createAPI(factories) {
    const pool = modules(factories);
    const processImage = createOptimizer(pool);
    const lite = !factories.avif;
    async function run(input, settings, operation) {
        const p = options(settings, operation);
        if (lite && p.format === "avif")
            throw new KotsubuError("UNSUPPORTED_FORMAT", "This output needs the full kotsubu entry point.");
        const { data, output } = await readInput(input, p, operation === "optimize" ? pool : undefined);
        const kind = identify(data);
        if (!kind) throw new KotsubuError("UNSUPPORTED_FORMAT", "Unrecognized image format.");
        if (lite && !common.has(kind))
            throw new KotsubuError("UNSUPPORTED_FORMAT", "This input needs the full kotsubu entry point.");
        if (p.format === "svg" && kind !== "svg")
            throw new KotsubuError("UNSUPPORTED_CONVERSION", "Only SVG input can produce SVG.");

        const result = output ?? await processImage(data, kind, p, operation);
        if (result.status) throw codecError(result);
        const { width, height, frames } = result;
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
        return { action: "encoded", data: result.data, format, contentType, width, height, frames };
    }
    // V8 compiles a Wasm function when it first runs. Do this for the common
    // paths before a request has to pay for it.
    async function warmUp() {
        for (const [size, text] of samples) {
            const bytes = Uint8Array.from(atob(text), c => c.charCodeAt(0));
            if (lite && !common.has(identify(bytes))) continue;
            await run(bytes, { width: size, height: size }, "convert");
            await run(bytes, { width: size, height: size }, "optimize");
        }
    }
    return {
        convert: (input, options) => run(input, options, "convert"),
        optimize: (input, options) => run(input, options, "optimize"),
        metadata: (input, options) => run(input, options, "metadata"),
        warmUp,
    };
}
