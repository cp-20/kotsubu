// The methods of the binding for Cloudflare Images, for code that was written for it. `make` gets the options, and `open()` for the original.
import { patiently } from "../engine/options.mjs";

/** What the binding of Cloudflare throws: the same words in front, and a number of https://developers.cloudflare.com/images/reference/troubleshooting/ */
export class ImagesError extends Error {
    constructor(operation, code, message, options) {
        super(`IMAGES_${operation}_ERROR ${code}: ${message}`, options);
        this.code = code;
    }
}
const codes = { INVALID_INPUT: 9412, UNSUPPORTED_FORMAT: 9412, LIMIT_EXCEEDED: 9402, UNSUPPORTED_CONVERSION: 9520, INVALID_OPTIONS: 9432 };
const invalid = (message, operation = "TRANSFORM") => { throw new ImagesError(operation, 9432, message); };
const failed = (operation, error) => error instanceof ImagesError ? error : new ImagesError(operation, codes[error?.code] ?? 9523, error?.message ?? String(error), { cause: error });

const formats = { "image/avif": "avif", "image/webp": "webp", "image/jpeg": "jpeg", "image/png": "png" };
const sides = { left: { x: 0 }, right: { x: 1 }, top: { y: 0 }, bottom: { y: 1 }, center: {} };
const given = options => Object.entries(options ?? {}).filter(([, value]) => value !== undefined);

/** One call of transform() as options of convert(). Whatever wouldn't look the same is an error, and not a surprise. */
function resized(steps) {
    const { width, height, fit = "scale-down", gravity, ...others } = Object.fromEntries(steps.flatMap(given));
    const [other] = Object.keys(others);
    if (other) invalid(`Kotsubu can't do ${other}.`);
    if (steps.filter(step => given(step).length).length > 1) invalid("Kotsubu makes one step of transform(), and not several.");
    if (!["scale-down", "contain", "cover", "crop", "aspect-crop"].includes(fit)) invalid(`Kotsubu can't do fit ${JSON.stringify(fit)}.`);
    const size = { ...width !== undefined && { width }, ...height !== undefined && { height } };
    if (fit === "scale-down" || fit === "contain" || !width || !height) return size;
    const point = typeof gravity === "string" ? Object.hasOwn(sides, gravity) && sides[gravity] : gravity ?? {}, { x, y, mode = "remainder" } = point || {};
    if (!point || mode !== "remainder") invalid(`Kotsubu can't do gravity ${JSON.stringify(gravity)}.`);
    return { ...size, fit: "cover", position: { ...x !== undefined && { x }, ...y !== undefined && { y } } };
}

class Result {
    #made;
    constructor(made) { this.#made = made; }
    contentType() { return this.#made.contentType; }
    image(options) {
        if (options?.encoding) invalid(`Kotsubu can't do encoding ${JSON.stringify(options.encoding)}.`);
        return new Response(this.#made.data).body;
    }
    response(options) {
        const headers = new Headers(options?.headers);
        headers.set("Content-Type", this.#made.contentType);
        return new Response(this.#made.data, { headers });
    }
}

class Transformer {
    #make; #body; #key; #steps = []; #consumed = false;
    constructor(make, body, { encoding, key = crypto.randomUUID() } = {}) {
        if (encoding) invalid(`Kotsubu can't do encoding ${JSON.stringify(encoding)}.`);
        this.#make = make;
        this.#body = body;
        this.#key = key;
    }
    transform(step) { this.#steps.push(step); return this; }
    draw() { return invalid("Kotsubu can't do draw()."); }
    async output({ format, quality, anim = true, ...others } = {}) {
        if (this.#consumed) throw new ImagesError("TRANSFORM", 9525, "ImageTransformer consumed; you may only call .output() or draw a transformer once");
        this.#consumed = true;
        try {
            const [other] = given(others);
            if (other) invalid(`Kotsubu can't do ${other[0]}.`);
            if (!anim) invalid("Kotsubu can't make a still picture from an animation.");
            if (!Object.hasOwn(formats, format)) throw new ImagesError("TRANSFORM", 9520, `Kotsubu can't write ${format}.`);
            const options = { ...resized(this.#steps), format: formats[format], ...quality !== undefined && { quality } };
            let gone = false;
            // Nobody can read it twice, and nobody keeps the result.
            const open = async () => { if (gone) throw new ImagesError("TRANSFORM", 9523, "Somebody has read this stream already."); gone = true; return { body: this.#body, size: 0, once: true }; };
            return new Result(await this.#make({ key: this.#key + JSON.stringify(options), open, options: patiently(options) }));
        } catch (error) {
            // Nobody else can read it any more.
            if (!this.#body.locked) this.#body.cancel?.().catch(() => {});
            throw failed("TRANSFORM", error);
        }
    }
}

export const binding = (make, metadata) => ({
    input: (body, options) => new Transformer(make, body, options),
    async info(body, options) {
        if (options?.encoding) invalid(`Kotsubu can't do encoding ${JSON.stringify(options.encoding)}.`, "INFO");
        try {
            const { contentType, byteLength, originalWidth, originalHeight } = await metadata(body);
            return contentType === "image/svg+xml" ? { format: contentType } : { format: contentType, fileSize: byteLength, width: originalWidth, height: originalHeight };
        } catch (error) { throw failed("INFO", error); }
    },
    text: () => invalid("Kotsubu can't do text()."),
    get hosted() { return invalid("Kotsubu keeps no pictures, so there is no hosted."); },
});
