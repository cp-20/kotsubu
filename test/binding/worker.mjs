// Calls of the binding for Cloudflare Images, as JSON. ?own uses that of Kotsubu, and ?here the same without a Durable Object.
import { env } from "cloudflare:workers";
import { Images, imagesBinding } from "./dist/cloudflare.mjs";

export { Images };
const bindings = { cloudflare: () => env.IMAGES, own: request => imagesBinding({ request }), alone: () => imagesBinding(), here: () => imagesBinding({ objects: {} }) };
const done = error => Response.json({ name: error.constructor.name, code: error.code, message: error.message }, { status: 500 });
export default {
    async fetch(request) {
        const { searchParams } = new URL(request.url), images = bindings[searchParams.get("with")](request), { info, steps = [], output, twice, method, image } = JSON.parse(searchParams.get("call"));
        // Somebody who still sends a file while the answer comes would lose the connection, and that isn't what these tests are about.
        const body = new Response(await request.arrayBuffer()).body;
        try {
            if (info) return Response.json(await images.info(body));
            if (method === "hosted") return Response.json(Boolean(images.hosted));
            if (method === "text") return Response.json(Boolean(images.text("a", {})));
            let transformer = images.input(body);
            if (method === "draw") transformer = transformer.draw(new Response("").body);
            for (const step of steps) transformer = transformer.transform(step);
            const result = await transformer.output(output);
            if (twice) await transformer.output(output);
            return image ? new Response(result.image(), { headers: { "Content-Type": result.contentType() } }) : result.response({ headers: { "Cache-Control": "max-age=9", "Content-Type": "text/html" } });
        } catch (error) { return done(error); }
    },
};
