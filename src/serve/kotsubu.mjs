// The class that everybody uses. It learns from a provider where it runs, and the entry point says which formats there are.
import { KotsubuError } from "../errors.mjs";
import { answering } from "./answer.mjs";
import { patiently } from "../engine/options.mjs";
import { offer, offered } from "./formats.mjs";
import { here, quickly } from "./here.mjs";
import { check } from "./known.mjs";
import { memory } from "./memory.mjs";
import { original } from "./original.mjs";
import { personal, site } from "./site.mjs";

const invalid = message => { throw new KotsubuError("INVALID_OPTIONS", message); };
const PICTURE = ["width", "height", "dpr", "fit", "position", "format", "quality", "lossless", "frame", "effort"], FETCH = ["origin", "source", "widths", ...PICTURE];
const others = { accept: "fetch() reads from the request which formats the browser shows. For one format, use the option format." };
const wrong = "Write export default { fetch: request => images.fetch(request) }. Whoever calls fetch gives it more than the request, and that isn't for Kotsubu.";
const simple = options => { const kind = Object.getPrototypeOf(options); return kind === null || Object.getPrototypeOf(kind) === null; };

/** Bytes come as often as somebody wants, and a stream only once. */
const given = input => {
    let gone = false;
    return async () => {
        const body = input instanceof Blob ? input.stream() : input, stream = !!body?.getReader && !(input instanceof Blob);
        if (gone) throw new KotsubuError("INVALID_INPUT", "Somebody has read this stream already.");
        gone = stream;
        return { body, size: input?.size ?? input?.byteLength ?? 0, ...input?.type && { type: input.type } };
    };
};

const insides = new WeakMap();
/** What other parts of this package need of a Kotsubu: its provider, the name of its formats, and answers with a name for the cache. Nobody else gets that. */
export const inside = images => insides.get(images);

/** `make` gives the functions for `parts`. Without `parts`, the option formats says which ones. */
export function kotsubuOf(parts, make) {
    const usual = parts && offer(parts, make);
    return class Kotsubu {
        #provider; #formats; #answer; #here;
        constructor(provider, options) {
            if (typeof provider === "function") invalid("The first argument is what cloudflare() or node() gives: new Kotsubu(cloudflare()).");
            if (provider && !provider.run && options === undefined) [provider, options] = [undefined, provider];
            if (provider && typeof provider.run !== "function") invalid("A provider needs the function run.");
            if (options !== undefined && (typeof options !== "object" || !options)) invalid("Expected an options object.");
            check(options, ["onError", ...parts ? [] : ["formats"]], parts && { formats: "The option formats is for kotsubu/custom. This entry has all of its formats." });
            if (!parts && !(Array.isArray(options?.formats) && options.formats.every(part => part?.reads || part?.writes))) invalid("Say which formats you need, with what kotsubu/read/jpeg, kotsubu/write/webp and so on give: new Kotsubu({ formats: [jpeg, webp] }).");
            this.#formats = usual ?? offer(options.formats, make);
            this.#here = !provider;
            this.#provider = provider ?? { run: quickly };
            if (!this.#provider.cache) { const own = Object.create(this.#provider), cache = memory(); Object.defineProperty(own, "cache", { value: cache }); this.#provider = own; }
            this.#answer = answering(this.#provider, { formats: this.#formats, onError: options?.onError ?? ((error, request) => console.error(`${request.url} stays as it is:`, error)) });
            insides.set(this, { provider: this.#provider, formats: this.#formats, answer: this.#answer });
            for (const name of ["fetch", "convert", "optimize", "metadata", "placeholder", "warmUp", "run"]) this[name] = this[name].bind(this);
        }

        async fetch(request, options = {}, ...more) {
            if (more.length || typeof options !== "object" || !options || !simple(options)) invalid(wrong);
            check(options, FETCH, others);
            const { origin, source, ...chosen } = options, picture = patiently(chosen), answer = this.#answer, { pathname } = new URL(request.url);
            if (origin !== undefined && source !== undefined) invalid("Use either origin or source.");
            if (picture.format === "auto") invalid('There is no format "auto". Leave out the option format, and each browser gets the smallest file that it shows.');
            if (picture.widths && !(Array.isArray(picture.widths) && picture.widths.length && picture.widths.every(n => Number.isInteger(n) && n > 0))) invalid("The option widths must be an array of numbers.");
            if (origin === undefined && source === undefined) {
                if (!this.#provider.site) invalid("Say where the originals are, with the option origin or source.");
                return await site(answer, asked => this.#provider.site(asked), request, picture);
            }
            if (request.method !== "GET" && request.method !== "HEAD") return new Response(null, { status: 405, headers: { Allow: "GET, HEAD" } });
            if (typeof source === "function") {
                const give = async () => original(await source());
                if (request.headers.has("Cookie") || request.headers.has("Authorization")) return await personal(answer, give, request, picture);
                return await answer(request, { ...picture, open: give, key: ["source", request.url] });
            }
            if (origin !== undefined && !/^https?:\/\/[^/?#]+[^?#]*$/.test(origin)) invalid('The option origin must be the address of a website, such as "https://example.com".');
            if (source !== undefined && typeof source !== "string" && !(source instanceof URL)) invalid("The option source must be an address, or a function that gives the original.");
            const address = source === undefined ? String(origin).replace(/\/$/, "") + pathname : String(source);
            return await answer(request, { ...picture, open: headers => fetch(address, headers && { headers }), key: address });
        }

        /** Work for the provider that isn't for a visitor. It gives the same file as here. */
        async #ask(task, input, options) {
            const result = await this.#provider.run({ task, key: crypto.randomUUID(), options: task === "convert" || task === "optimize" ? { effort: "fast", ...options } : options, formats: this.#formats, hurry: true, open: given(input) });
            if (!result) throw new KotsubuError("CODEC_ERROR", "The provider gave no result.");
            const { rough, tag, ...rest } = result;
            return rest;
        }
        async convert(input, options) { return await this.#ask("convert", input, options); }
        async optimize(input, options) { return await this.#ask("optimize", input, options); }
        async metadata(input, options) { return await this.#ask("metadata", input, options); }
        async placeholder(input, options) { return await this.#ask("placeholder", input, options); }
        async warmUp(options) {
            if (!this.#here) invalid("warmUp() is for a Kotsubu without a provider. With one, the pictures are made somewhere else, so there is nothing to warm up here.");
            await offered(this.#formats).functions.warmUp(options);
        }
        async run(job) { return await here({ ...job, formats: this.#formats }); }
    };
}
