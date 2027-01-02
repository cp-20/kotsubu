import { withImages as opennext } from "kotsubu/opennext";
import { withImages as vinext } from "kotsubu/vinext";
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
import { imagesBinding } from "kotsubu/cloudflare-images";
export { Images, Pictures } from "kotsubu/cloudflare";

declare const bucket: R2Bucket;
const images = new Kotsubu(cloudflare({ keep: true }));
export default {
    fetch: request => images.fetch(request, { source: () => bucket.get(new URL(request.url).pathname.slice(1)), width: 800 }),
} satisfies ExportedHandler;
export const website = { fetch: request => images.fetch(request) } satisfies ExportedHandler;
// @ts-expect-error On Cloudflare, it's only on or off.
cloudflare({ keep: "./pictures" });

// Code that was written for the binding of Cloudflare takes that of Kotsubu.
const next = async (images: ImagesBinding, body: ReadableStream<Uint8Array>) => (await images.input(body).transform({ width: 640, fit: "scale-down" }).output({ format: "image/webp", quality: 75 })).response();
export const binding = (request: Request, body: ReadableStream<Uint8Array>) => Promise.all([next(imagesBinding(), body), next(imagesBinding({ request }), body)]);
export const sites = [vinext({ fetch: () => new Response }, { quality: 70, keep: true }), opennext({ fetch: () => new Response, scheduled() {} }, { effort: "small" }).scheduled];
