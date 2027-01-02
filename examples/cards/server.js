import { readFile } from "node:fs/promises";
import { Kotsubu } from "kotsubu";
import { listen, node } from "kotsubu/node";
import satori from "satori";

const images = new Kotsubu(node());
const titles = { "/cards/hello.png": "Hello, world! 👋", "/cards/smaller.png": "How we made all of our pictures smaller" };
const bold = await readFile("node_modules/@fontsource/inter/files/inter-latin-700-normal.woff");

const card = title => ({ type: "div", props: { children: title, style: {
    width: "100%", height: "100%", display: "flex", alignItems: "center", padding: 80, boxSizing: "border-box",
    fontSize: 84, color: "white", backgroundImage: "linear-gradient(135deg, #1e3a8a, #9333ea)",
} } });
// Emoji are pictures, because the font has none.
const emoji = async (kind, text) => kind === "emoji"
    ? "data:image/svg+xml;base64," + await readFile(`node_modules/@twemoji/svg/${text.codePointAt(0).toString(16)}.svg`, "base64") : [];
const draw = title => satori(card(title), {
    width: 1200, height: 630, fonts: [{ name: "Inter", data: bold, weight: 700 }], loadAdditionalAsset: emoji,
});

listen(Number(process.env.PORT ?? 3000), request => {
    const title = titles[new URL(request.url).pathname];
    return images.fetch(request, { source: async () => title ? Buffer.from(await draw(title)) : null, format: "png" });
});
