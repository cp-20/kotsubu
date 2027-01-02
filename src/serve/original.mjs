// What the option source can give, as a Response
import { KotsubuError } from "../errors.mjs";

/** A file of R2, or of anything else with such objects */
const stored = one => typeof one.httpEtag === "string" && "body" in one;

/** R2 says for each file which bytes it gave, also if these are all of them. `size` is always that of the whole file. */
function part({ range, size }) {
    if (!range || typeof range !== "object" || !(size > 0)) return false;
    const { offset = 0, length = size - offset, suffix } = range;
    return Math.min(suffix ?? length, size) < size;
}

/** An original as a Response. Nothing is a 404. */
export function original(found) {
    if (found === null || found === undefined) return new Response(null, { status: 404 });
    // The cache would keep a picture with only a part of its pixels.
    if (found.status === 206 || part(found)) throw new KotsubuError("INVALID_OPTIONS", "The option source gave a part of a file. Ask for it without the header Range, and for a file of R2 without the option range.");
    if (found instanceof Response) return found;
    if (found instanceof Blob) return new Response(found.stream(), { headers: { "Content-Length": found.size, ...found.type && { "Content-Type": found.type }, ...found.lastModified && { "Last-Modified": new Date(found.lastModified).toUTCString() } } });
    if (found instanceof ArrayBuffer || ArrayBuffer.isView(found)) return new Response(found, { headers: { "Content-Length": found.byteLength } });
    if (typeof found === "object" && stored(found)) {
        // With an if, as get() of R2 has it, there can be a file without its bytes.
        if (!found.body) throw new KotsubuError("INVALID_OPTIONS", "The option source gave a file of R2 without its bytes. Use get() without onlyIf.");
        const headers = new Headers({ "Content-Length": found.size, ETag: found.httpEtag }), { contentType, cacheControl } = found.httpMetadata ?? {};
        if (contentType) headers.set("Content-Type", contentType);
        if (cacheControl) headers.set("Cache-Control", cacheControl);
        return new Response(found.body, { headers });
    }
    // Responses of another copy of the platform, such as those of a test
    if (typeof found === "object" && typeof found.status === "number" && found.headers?.get) return found;
    throw new KotsubuError("INVALID_OPTIONS", "The option source has to give a Response, a file of R2, a Blob, bytes or null.");
}
