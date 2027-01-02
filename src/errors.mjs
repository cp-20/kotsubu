export const MAX_INPUT_BYTES = 32 * 1024 * 1024;
// Up to here, there is always enough memory. Larger files are tried, and somebody who reads several at once has to take them one by one.
export const SURE_BYTES = 8 * 1024 * 1024;
// A file that nobody needs as a whole only takes time. This one is about three times as large as a photo with 200 megapixels.
export const MOST_COMING_BYTES = 256 * 1024 * 1024;

export class KotsubuError extends Error {
    constructor(code, message, options) {
        super(message, options);
        this.name = "KotsubuError";
        this.code = code;
    }
}

const statuses = new Map([
    [400, ["INVALID_OPTIONS", "The codec rejected the requested options."]],
    [409, ["UNSUPPORTED_CONVERSION", "This output cannot preserve the animation. Try WebP."]],
    [413, ["LIMIT_EXCEEDED", "The image exceeds a codec limit. Try a smaller input or output size."]],
    [415, ["UNSUPPORTED_FORMAT", "No supported representation of this image is available."]],
    [422, ["DECODE_FAILED", "The decoder could not read this image."]],
    [500, ["CODEC_ERROR", "The image codec failed."]],
]);

// For the largest JPEG files, see jpeg-reader.c
const half = "This JPEG file is so large that the result can only have half of its width and height, or less. Set a smaller width or height.";

// The option is for Mermaid 11 and 12. Later versions do that unless somebody asks for HTML.
const html = "Kotsubu can't draw the HTML text in this SVG file (foreignObject). Save it with plain SVG text instead. For Mermaid, that is the option htmlLabels: false.";

export function codecError({ status, cause, half: larger, html: words }) {
    if (cause instanceof KotsubuError) return cause;
    const [code, message] = statuses.get(status) ?? statuses.get(500);
    return new KotsubuError(code, larger ? half : words ? html : message, cause ? { cause } : undefined);
}
