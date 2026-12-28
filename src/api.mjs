import { KotsubuError, codecError } from "./errors.mjs";
import { readInput } from "./engine/input.mjs";
import { modules } from "./engine/modules.mjs";
import { createOptimizer } from "./engine/optimizer.mjs";
import { choices, chosen, fits } from "./engine/options.mjs";
import { identify, mime } from "./engine/policy.mjs";
import { warmUp } from "./engine/warm-up.mjs";

const outputs = ["webp", "png", "jpeg", "baseline-jpeg", "avif"];
// AVIF and HEIC need modules that the lite entry doesn't have.
const common = new Set(["jpeg", "png", "gif", "webp", "tiff", "bmp", "svg"]);

function invalid(message) {
    throw new KotsubuError("INVALID_OPTIONS", message);
}

function options(input = {}, operation) {
    if (!input || typeof input !== "object" || Array.isArray(input))
        invalid("Expected an options object.");
    for (const key of Reflect.ownKeys(input)) {
        if (key !== "width" && key !== "height" &&
            (operation === "metadata" || (key !== "format" && key !== "quality" && !Object.hasOwn(choices, key))))
            invalid("Unknown option: " + String(key));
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
    const ways = chosen(input);
    if (ways < 0)
        invalid("Expected one of these values: " + Object.entries(choices).map(([name, all]) => name + " " + all.join(", ")).join("; ") + ".");
    if (!fits(format, input.lossless))
        invalid(`The option lossless: ${input.lossless} makes no sense for ${format}.`);
    return { width: width ?? 0, height: height ?? 0, format, quality, ways };
}

export function createAPI(factories) {
    const pool = modules(factories);
    const processImage = createOptimizer(pool);
    const lite = !factories.avif;
    async function run(input, settings, operation) {
        const p = options(settings, operation);
        if (lite && p.format === "avif")
            throw new KotsubuError("UNSUPPORTED_FORMAT", "This output needs the full kotsubu entry point.");
        const data = await readInput(input);
        const kind = identify(data);
        if (!kind) throw new KotsubuError("UNSUPPORTED_FORMAT", "Unrecognized image format.");
        if (lite && !common.has(kind))
            throw new KotsubuError("UNSUPPORTED_FORMAT", "This input needs the full kotsubu entry point.");
        if (p.format === "svg" && kind !== "svg")
            throw new KotsubuError("UNSUPPORTED_CONVERSION", "Only SVG input can produce SVG.");

        const result = await processImage(data, kind, p, operation);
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
    const convert = (input, options) => run(input, options, "convert");
    return {
        convert,
        optimize: (input, options) => run(input, options, "optimize"),
        metadata: (input, options) => run(input, options, "metadata"),
        warmUp: () => warmUp(convert).then(pool.touch),
    };
}
