import { convert, metadata, warmUp, KotsubuError, type ConvertOptions } from "kotsubu/browser";
import { Kotsubu, KotsubuError as Same } from "kotsubu";
import { node } from "kotsubu/node";

const here = new Kotsubu(node());
const options = { width: 2000, format: "avif" } satisfies ConvertOptions<"avif">;
export async function smaller(file: Blob) {
    const mime: "image/avif" = (await convert(file, options)).contentType, same: "image/avif" = (await here.convert(file, options)).contentType;
    return [mime, same, (await metadata(file)).width, KotsubuError === Same];
}
await warmUp({ format: "avif" });
// @ts-expect-error A file is no address.
await convert("photo.jpg");
