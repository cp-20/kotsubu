import { DurableObject } from "cloudflare:workers";
import bold from "@fontsource/inter/files/inter-latin-700-normal.woff";
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
import layout from "satori/layout.wasm";
import satori, { init } from "satori/standalone";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());
const titles = { "/cards/hello.png": "Hello, world!", "/cards/smaller.png": "How we made all of our pictures smaller" };

const card = title => ({ type: "div", props: { children: title, style: {
    width: "100%", height: "100%", display: "flex", alignItems: "center", padding: 80, boxSizing: "border-box",
    fontSize: 84, color: "white", backgroundImage: "linear-gradient(135deg, #1e3a8a, #9333ea)",
} } });

// The first card takes more than the 10 ms that a Worker has on the free plan. An object has 30 s.
export class Cards extends DurableObject {
    #ready = init(layout);
    async draw(title) {
        await this.#ready;
        return satori(card(title), { width: 1200, height: 630, fonts: [{ name: "Inter", data: bold, weight: 700 }] });
    }
}

export default {
    fetch(request, env) {
        const title = titles[new URL(request.url).pathname];
        return images.fetch(request, {
            source: async () => title ? new TextEncoder().encode(await env.CARDS.getByName("cards").draw(title)) : null,
            format: "png",
        });
    },
};
