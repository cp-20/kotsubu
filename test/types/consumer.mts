import { accepted, convert, optimize, metadata, placeholder, warmUp, KotsubuError, MAX_INPUT_BYTES, type ErrorCode } from "kotsubu";
import * as lite from "kotsubu/lite";
import { Kotsubu } from "kotsubu/custom";
import { convert as toAvif } from "kotsubu/avif";
import { convert as toWebp, placeholder as toPlaceholder } from "kotsubu/webp";
// @ts-expect-error A placeholder is a WebP file.
import { placeholder as none } from "kotsubu/avif";
import readJpeg from "kotsubu/read/jpeg";
import writeAvif from "kotsubu/write/avif";
import writeJpeg from "kotsubu/write/jpeg";
import writePng from "kotsubu/write/png";
import writeWebp from "kotsubu/write/webp";

async function thumbnail(request: Request) {
    if (!request.body) throw new Error();
    const bytes = await request.clone().arrayBuffer();
    const webp: "image/webp" = (await convert(bytes, { width: 50, dpr: 2 })).contentType;
    const poster: "image/jpeg" = (await convert(bytes, { format: "jpeg", frame: 0 })).contentType;
    const avif: "image/avif" = (await convert(bytes, { format: "avif" })).contentType;
    const png: "png" = (await lite.convert(bytes, { format: "png" })).format;
    const jpeg: "jpeg" = (await lite.convert(bytes, { format: "baseline-jpeg" })).format;
    const vector = await optimize(bytes, { format: "svg" });
    if (vector.action === "svg") {
        const mime: "image/svg+xml" = vector.contentType;
    }
    const preferred = await optimize(request.body, { quality: 95, effort: "small", lossless: true });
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
await warmUp({ format: "auto" });
await warmUp({ format: "avif" });
await lite.warmUp({ format: "auto" });
// @ts-expect-error The lite entry has no writer for AVIF.
await lite.warmUp({ format: "avif" });
// @ts-expect-error The pictures have their own sizes.
await warmUp({ width: 9 });
await lite.convert(new Uint8Array(), { accept: "image/webp", effort: "balanced" });
// @ts-expect-error The effort stands for the time.
await convert(new Uint8Array(), { cpuMs: 50 });
// @ts-expect-error The colors follow from the others.
await convert(new Uint8Array(), { colors: "fine" });
// @ts-expect-error It can only be left out.
await convert(new Uint8Array(), { lossless: false });

const bytes = new Uint8Array();
const dimensions = await metadata(bytes, { height: 32 });
const fits: number = dimensions.width;
const { dataURL, color, width: shownWidth }: lite.Placeholder = await placeholder(bytes, { width: 800, height: 300, fit: "cover", position: { y: 0.3 }, frame: 2 });
await lite.placeholder(await toPlaceholder(bytes).then(() => bytes));
// @ts-expect-error It always looks the same.
await placeholder(bytes, { quality: 50 });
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
const limits: 33554432[] = [MAX_INPUT_BYTES, lite.MAX_INPUT_BYTES];
const input: lite.ImageInput = new Blob([bytes]).stream();
const info = await lite.metadata(input, { width: 10, height: 20, dpr: 1.5, fit: "cover", position: { y: 0.3 } });
// @ts-expect-error There are no names for places.
await convert(bytes, { width: 10, height: 20, fit: "cover", position: "center" });
const original: [number, number, number] = [info.originalWidth, info.originalHeight, info.byteLength];
const baseline: "image/jpeg" = (await convert(bytes, { format: "baseline-jpeg" })).contentType;
const liteFormats: lite.ImageFormat[] = ["png", "bmp", "svg", "jpeg", "gif", "tiff", "webp"];
const best = await lite.optimize(bytes);
const owned: Uint8Array<ArrayBuffer> = best.data;
if (best.action === "encoded") {
    const raster: "jpeg" | "png" | "webp" = best.format;
} else if (best.action === "repacked") {
    const size: [number, number, number] = [best.width, best.height, best.frames], jpeg: "image/jpeg" = best.contentType;
} else {
    // @ts-expect-error Neither a retained source nor a compact vector has measured dimensions.
    best.frames;
}

// @ts-expect-error Lite cannot encode AVIF.
await lite.convert(bytes, { format: "avif" });
// @ts-expect-error Lite cannot optimize to AVIF either.
await lite.optimize(bytes, { format: "avif" });
// @ts-expect-error Lite has no AVIF decoder.
const avif: lite.ImageFormat = "avif";
// @ts-expect-error A compact SVG is only an optimization candidate.
await convert(bytes, { format: "svg" });
await metadata(new Blob([bytes]));
// @ts-expect-error A stream supplies byte chunks, never strings.
await convert(new ReadableStream<string>());
// @ts-expect-error No arbitrary format strings.
await convert(bytes, { format: "bmp" });
// @ts-expect-error No URL fetching.
await optimize("https://example.org/");
// @ts-expect-error Metadata takes bounds only.
await metadata(bytes, { quality: 90 });
// @ts-expect-error Each option only has its own values.
await convert(bytes, { effort: "auto" });
// @ts-expect-error They aren't for metadata either.
await lite.metadata(bytes, { effort: "small" });

// Only the formats of these writers, and WebP without a format only if its writer is there
const some = new Kotsubu({ formats: [readJpeg, writeWebp, writeJpeg] }), someWebp: "webp" = (await some.convert(bytes)).format;
const someJpeg: "jpeg" = (await some.convert(bytes, { format: "baseline-jpeg", width: 9 })).format;
// @ts-expect-error There is no writer for AVIF.
await some.convert(bytes, { format: "avif" });
await some.optimize(bytes, { quality: 80 });
await some.optimize(bytes, { quality: "auto" });
// @ts-expect-error There is no other name for a quality.
await some.optimize(bytes, { quality: "best" });
await some.optimize(bytes, { format: "svg" });
await some.warmUp();
await some.warmUp({ format: "jpeg" });
// @ts-expect-error There is no writer for AVIF.
await some.warmUp({ format: "avif" });
const avifOnly: Kotsubu<"avif"> = new Kotsubu({ formats: [readJpeg, writeAvif] });
const someAvif: "avif" = (await avifOnly.convert(bytes)).format;
await avifOnly.optimize(bytes, { width: 9 });
// @ts-expect-error There is no writer for WebP.
await avifOnly.convert(bytes, { format: "webp" });
const twoFormats = new Kotsubu({ formats: [readJpeg, writePng, writeJpeg] }), someDefault: "jpeg" = (await twoFormats.convert(bytes)).format;
const presetWebp: "webp" = (await toWebp(bytes, { width: 9 })).format, presetAvif: "avif" = (await toAvif(bytes, { quality: 60 })).format;
// @ts-expect-error This entry has no writer for JPEG.
await toWebp(bytes, { format: "jpeg" });
const someWidth: number = (await avifOnly.metadata(bytes, { width: 9 })).width;
// @ts-expect-error Names aren't parts.
new Kotsubu({ formats: ["jpeg"] });

// The formats of `format: "auto"` follow from the list, or from the writers of the entry
const header = new Request("https://example.org").headers.get("Accept");
const automatic: "avif" | "webp" | "jpeg" | "png" = (await convert(bytes, { format: "auto", accept: header, width: 9 })).format;
// @ts-expect-error It can also be another one than WebP.
const onlyWebp: "webp" = (await convert(bytes, { format: "auto" })).format;
const listed: "avif" | "webp" = (await convert(bytes, { format: "auto", accept: ["avif", "webp", "gif"] })).format;
const unlisted: "webp" = (await convert(bytes, { format: "auto", accept: ["tiff"] })).format;
const liteAutomatic: "webp" | "jpeg" | "png" = (await lite.convert(bytes, { format: "auto", accept: header })).format;
const someAutomatic: "webp" | "jpeg" = (await some.convert(bytes, { format: "auto", accept: header })).format;
const avifAutomatic: "avif" = (await avifOnly.convert(bytes, { format: "auto" })).format;
await optimize(bytes, { format: "auto", accept: header, quality: 80, effort: "small" });
await convert(bytes, { format: "auto", accept: header, quality: "auto" });
// With `accept`, the format is "auto" also if nobody says so.
const wanted: "avif" | "webp" | "jpeg" | "png" = (await convert(bytes, { accept: header, width: 9 })).format;
// @ts-expect-error It can also be another one than WebP.
const alsoWebp: "webp" = (await convert(bytes, { accept: header })).format;
const wantedOf: "avif" | "webp" = (await convert(bytes, { accept: ["avif", "webp"] })).format;
const someWanted: "webp" | "jpeg" = (await some.convert(bytes, { accept: header })).format;
const liteWanted: "webp" | "jpeg" | "png" = (await lite.convert(bytes, { accept: header, quality: 80 })).format;
await optimize(bytes, { accept: header });
const key: string = accepted(header).join();
// @ts-expect-error `accept` is only for the format "auto".
await convert(bytes, { format: "webp", accept: header });
// @ts-expect-error A list has names of formats, not media types.
await convert(bytes, { format: "auto", accept: ["image/webp"] });
