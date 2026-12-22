// The loader inserts one engine import and adapter into the benchmark
// bundle. No timing instrumentation or source rewriting inside the codecs.
import { transform } from "./transform.mjs";

export default {
    async fetch(request) {
        const params = new URL(request.url).searchParams;
        const image = new Uint8Array(await request.arrayBuffer());
        const width = Number(params.get("w"));
        const height = Number(params.get("h"));
        const quality = Number(params.get("q"));
        const count = Number(params.get("n"));
        if (!quality) return new Response(image.subarray(0, 1));
        try {
            let result;
            for (let i = 0; i < count; i++)
                result = await transform(image, { width, height, quality, format: "webp" });
            return new Response(result.data, {
                headers: {
                    "Content-Type": result.contentType ?? "image/webp",
                    "X-Action": result.action ?? "encoded",
                },
            });
        } catch {
            return new Response(null, { status: 422 });
        }
    },
};
