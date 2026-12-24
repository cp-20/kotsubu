import { convert, optimize, metadata, warmUp, KotsubuError, type ErrorCode } from "kotsubu";
import * as lite from "kotsubu/lite";

async function thumbnail(request: Request) {
    if (!request.body) throw new Error();
    const bytes = await request.clone().arrayBuffer();
    const webp: "image/webp" = (await convert(bytes, { width: 50 })).contentType;
    const avif: "image/avif" = (await convert(bytes, { format: "avif" })).contentType;
    const png: "png" = (await lite.convert(bytes, { format: "png" })).format;
    const jpeg: "jpeg" = (await lite.convert(bytes, { format: "baseline-jpeg" })).format;
    const vector = await optimize(bytes, { format: "svg" });
    if (vector.action === "svg") {
        const mime: "image/svg+xml" = vector.contentType;
    }
    const preferred = await optimize(request.body, { quality: 95 });
    if (preferred.action === "encoded") {
        const frames: number = preferred.frames;
    } else {
        // @ts-expect-error Choosing the original does not promise a resize.
        preferred.width;
    }
    return new Response(preferred.data, { headers: { "Content-Type": preferred.contentType } });
}

const ready: Promise<void>[] = [warmUp(), lite.warmUp()];
// @ts-expect-error The pictures are built in.
await warmUp(new Uint8Array());

const bytes = new Uint8Array();
const dimensions = await metadata(bytes, { height: 32 });
const fits: number = dimensions.width;
const encoded = await lite.convert(bytes);
const kind: "webp" = encoded.format;
const options: lite.ConvertOptions<"png"> = {};
// @ts-expect-error An optional format may be absent. The default is WebP.
const maybePng: "png" = (await lite.convert(bytes, options)).format;
// @ts-expect-error A type argument alone cannot select a different encoder.
await convert<"avif">(bytes);
// @ts-expect-error Lite also requires an explicit format for non-default output.
await lite.convert<"jpeg">(bytes, { width: 50 });
const drawing = await lite.optimize(bytes, { format: "svg" });
if (drawing.action === "svg") drawing.contentType satisfies "image/svg+xml";
const err = new KotsubuError("LIMIT_EXCEEDED", "Too large");
const code: ErrorCode = err.code;

// @ts-expect-error Lite cannot encode AVIF.
await lite.convert(bytes, { format: "avif" });
// @ts-expect-error No arbitrary format strings.
await convert(bytes, { format: "bmp" });
// @ts-expect-error No URL fetching.
await optimize("https://example.org/");
// @ts-expect-error Metadata takes bounds only.
await metadata(bytes, { quality: 90 });
