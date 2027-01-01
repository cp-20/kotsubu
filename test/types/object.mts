import { cloudflare, fromR2, Images } from "kotsubu/cloudflare";
import { serve } from "kotsubu/serve";

export { Images };
declare const bucket: R2Bucket, objects: DurableObjectNamespace<Images>;
const images = serve(cloudflare());
serve(cloudflare({ objects, each: 8 }));
serve({ ...cloudflare(), cache: caches.default });
export default {
    fetch: request => images(request, { source: async () => fromR2(await bucket.get(new URL(request.url).pathname.slice(1))), width: 800 }),
} satisfies ExportedHandler;
