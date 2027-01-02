# Cards for social networks

[Quick start](../README.md) · [Serve pictures](serve.md) · [On Cloudflare](cloudflare.md) · [API](api.md)

A link in a chat or on a social network often comes with a card, a picture of 1200 × 630 pixels with the title of the page. [Satori](https://github.com/vercel/satori) makes an SVG file from a title and a layout, and Kotsubu a PNG file from that.
Satori is a package of its own, and Kotsubu doesn't need it for anything else.

## In a Cloudflare Worker

```sh
npm install kotsubu satori @fontsource/inter
```

```js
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
```

`wrangler.json` has both objects, and says that fonts are data:

```json
{
    "name": "cards",
    "main": "worker.js",
    "compatibility_date": "2026-12-01",
    "rules": [{ "type": "Data", "globs": ["**/*.woff"] }],
    "durable_objects": { "bindings": [{ "name": "CARDS", "class_name": "Cards" }] },
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images", "Cards"] }]
}
```

Now `/cards/hello.png` is a card. In the HTML of the page, it needs its whole address:

```html
<meta property="og:image" content="https://example.com/cards/hello.png">
<meta name="twitter:card" content="summary_large_image">
```

- **Satori needs an object on the free plan.** A Worker has 10 ms of CPU time there. On Cloudflare, Satori took 62 ms for the first card and 1 to 6 ms for each of the next 11. A font for Japanese is larger: 210 ms for the first card in workerd on our server, instead of 90 ms.
  The Worker itself took 1 to 4 ms. It was 0.6 s until each of the first two cards was there, 0.1 to 0.5 s for the others, and 0.05 s for one from the cache.
- **Each address is made once,** and then comes from the cache. So if a title changes, change the address, too: `/cards/hello.png?v=2`.
- **Look up the title, and don't take it from the address.** Otherwise, everybody can put their own words on your cards.

## In Node.js

```sh
npm install kotsubu satori @fontsource/inter @twemoji/svg
```

```js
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
```

## What is on a card

- **Languages:** Satori turns all letters into shapes, so Kotsubu needs no font. Give Satori one that has your letters, as WOFF, TTF or OTF, such as `@fontsource/noto-sans-jp` for Japanese.
- **Emoji, logos and icons** can be SVG files. They are sharp at every size.
- **Make photos small first.** Satori puts the whole file into its SVG file, and that can have 1 MiB:

  ```js
  const { data, contentType } = await images.convert(photo, { width: 400, format: "jpeg" });
  const src = `data:${contentType};base64,${Buffer.from(data).toString("base64")}`;
  // In a Worker, data.toBase64() does the same without Buffer.
  // { type: "img", props: { src, width: 400, height: 400, style: { borderRadius: 200 } } }
  ```

## PNG or JPEG

**Take `format: "png"`, and `"jpeg"` for cards with a large photo.** Not all social networks show WebP and AVIF files. Of 24 cards that we made, 20 had no large photo. Their PNG files have 6 to 55 KB, and keep letters exactly as they are. With a photo behind
the title, a PNG file has 1,092 KB, and a JPEG file 111 KB.

If you call `convert` yourself, `accept: ["jpeg", "png"]` picks the better one for each card.

## Next to resvg

We made these 24 cards with resvg, too, with `@resvg/resvg-wasm` 2.6.2 on 2027-01-02: titles in English and Japanese, emoji, gradients, round photos, shadows, borders, masks and turned boxes. They look the same. From the SVG file to the PNG file, Kotsubu needs 17 ms in the median,
and resvg 90 ms. For each card, that is 2.7 to 35 times as fast. Both keep every pixel in their PNG files, and those of Kotsubu have 64% fewer bytes in the median.
