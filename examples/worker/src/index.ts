import { convert, KotsubuError, warmUp } from "kotsubu/lite";

// Compile the codecs while the Worker starts. This time does not count
// towards the CPU limit of a request.
await warmUp();

// This example accepts uploaded image bytes. Put authentication and rate
// limits in front of a public image endpoint.
export default {
    async fetch(request: Request): Promise<Response> {
        if (request.method !== "POST")
            return new Response("POST an image", { status: 405, headers: { Allow: "POST" } });
        if (!request.body) return new Response("Missing image", { status: 400 });
        try {
            // The body itself is the fastest input, also for large files.
            const image = await convert(request.body, { width: 128, height: 128, quality: 90 });
            return new Response(image.data, {
                headers: {
                    "Content-Type": image.contentType,
                    "X-Content-Type-Options": "nosniff",
                },
            });
        } catch (error) {
            if (!(error instanceof KotsubuError)) throw error;
            const status = error.code === "LIMIT_EXCEEDED" ? 413
                : error.code === "UNSUPPORTED_FORMAT" ? 415
                : error.code === "INVALID_INPUT" ? 400
                : error.code === "DECODE_FAILED" || error.code === "UNSUPPORTED_CONVERSION" ? 422
                : 500;
            return new Response(error.code, { status });
        }
    },
} satisfies ExportedHandler;
