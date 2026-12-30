// The Worker for all measurements. transform.mjs is the only part that differs between the engines.
import { transform } from "./transform.mjs";

export default {
    async fetch(request) {
        const [, format, quality, width, height] = new URL(request.url).pathname.split("/");
        const image = new Uint8Array(await request.arrayBuffer());
        if (format === "none") return new Response(image.subarray(0, 1));
        try {
            const result = await transform(image, { format, quality: quality === "auto" ? quality : +quality, width: +width, height: +height });
            const data = result.data ?? result;
            return new Response(data, { headers: { "content-type": result.contentType ?? "image/" + format, "x-size": `${result.width}x${result.height}` } });
        } catch (error) {
            return new Response(error.code ?? error.message, { status: 422 });
        }
    },
};
