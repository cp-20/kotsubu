import { withImages as opennext } from "kotsubu/opennext";
import { withImages as vinext } from "kotsubu/vinext";
import { cloudflare, fromR2, Images, imagesBinding } from "kotsubu/cloudflare";
import { serve } from "kotsubu/serve";

export { Images };
declare const bucket: R2Bucket, objects: DurableObjectNamespace<Images>;
const images = serve(cloudflare());
serve(cloudflare({ objects, each: 8 }));
serve({ ...cloudflare(), cache: caches.default });
export default {
    fetch: request => images(request, { source: async () => fromR2(await bucket.get(new URL(request.url).pathname.slice(1))), width: 800 }),
} satisfies ExportedHandler;

// Code that was written for the binding of Cloudflare takes that of Kotsubu.
const next = async (images: ImagesBinding, body: ReadableStream<Uint8Array>) => (await images.input(body).transform({ width: 640, fit: "scale-down" }).output({ format: "image/webp", quality: 75 })).response();
export const binding = (request: Request, body: ReadableStream<Uint8Array>) => Promise.all([next(imagesBinding(), body), next(imagesBinding({ request, objects, each: 2 }), body)]);
export const sites = [vinext({ fetch: () => new Response }, { quality: 70, objects, each: 2 }), opennext({ fetch: () => new Response, scheduled() {} }, { format: "webp", effort: "small" }).scheduled];
