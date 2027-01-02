// The front page of the website: what one second is enough for, a picture before and after, another one for a sharp screen, one's own picture, four numbers, and the code for a Worker.
// Everything else is on the page of first.mjs. play.mjs is the script: without it, all pictures and numbers are there, too.
import { readFileSync } from "node:fs";
import { alike, automatic, bundles, summary } from "./first.mjs";
import { change, html, whole } from "./parts.mjs";
import { ms, size, timed, times } from "./stats.mjs";

/** The picture before and after: a photo of the benchmark, and what Kotsubu makes of it with `accept` */
const example = { id: "photos/097", from: "flower.jpg", to: "flower.avif", about: "An orange dahlia" };
/** The same picture for a screen with two pixels in each CSS pixel, without the option `dpr` and with it */
const dense = { from: "pudding.avif", to: "pudding-2x.avif", about: "Caramel pudding on a wooden table" };
// One's own picture goes through the package of this commit, also when its numbers are still those of the version before. So this page has to wait for npm.
const { version } = JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8"));
/** For visitors without a picture at hand: a photo as an iPhone saves it. It comes from the repository of its author, through the server that also has the package. docs/iphone.avif is a small part of it. */
const phone = { url: "https://cdn.jsdelivr.net/gh/NeverMendel/heif-convert@d46bd3f1a1a3706d940d47870da18a9ac55e6217/tests/image.heic", page: "https://github.com/NeverMendel/heif-convert", by: "NeverMendel, MIT", about: "A lake between mountains" };
/** What a photo of a phone looks like on two pages with the same clock: one that converts it afterwards, and one that has a tiny picture in its HTML and converts it meanwhile. `w` comes from waiting.mjs.
    The first line is the way of the file, and the second one the conversion. Without the script, both are done. */
const waits = w => {
    const line = (from, to) => `<i style="--from:${(from / w.afterwards).toFixed(4)};--long:${((to - from) / w.afterwards).toFixed(4)}" data-from="${from}" data-to="${to}"></i>`;
    const side = (kind, end, from, before, has, about) => `<div class="side${kind} there" data-end="${end}"><div class="shot">${before}<img src="lake.avif" alt="${about}"><small>${has}</small></div><div class="bars" aria-hidden="true">${line(0, w.arrives)}${line(from, end)}</div><div class="n">${(end / 1000).toFixed(1)} s</div><p>${kind ? "Converted meanwhile" : "Converted afterwards"}</p></div>`;
    return `<section class="waits"><div class="in"><h2>Ready on arrival.</h2><p class="what">This iPhone photo arrives in a second.</p><div class="sides">
${side("", w.afterwards, w.arrives, "", "No placeholder", phone.about)}
${side(" ours", Math.max(w.arrives, w.meanwhile), 0, `<i style="background-image:url(${w.blur})"></i>`, "<code>placeholder()</code> in HTML", "")}
</div></div></section>`;
};
/** All that a Worker needs. The words between stars get the color. */
const inWorker = `import { cloudflare, Images } from "kotsubu/cloudflare";
import { serve } from "kotsubu/serve";

export { Images };
const images = serve(cloudflare());

export default {
  fetch: request => images(request, {
    source: "https://example.com/photo.jpg",
    *width: 800*,
  }),
};`;
/** ¼ says more than 0.24 */
const fraction = v => [[1 / 10, "⅒"], [1 / 8, "⅛"], [1 / 6, "⅙"], [1 / 5, "⅕"], [1 / 4, "¼"], [1 / 3, "⅓"], [1 / 2, "½"], [2 / 3, "⅔"]].find(([x]) => Math.abs(v / x - 1) < .08)?.[1] ?? `${Math.round(100 * v)}%`;
const slide = (before, after, kind = "") => `<div class="slide"${kind}><img ${before.image}><img ${after.image}><b><i>${before.size}</i><small>${before.name}</small></b><b><i>${after.size}</i><small>${after.name}</small></b><input type="range" aria-label="How much of each picture shows" min="0" max="100" value="50"></div>`;
/** Two circles whose areas are the two values */
const pair = (ours, theirs) => { const most = Math.max(ours, theirs), d = v => Math.sqrt(v / most).toFixed(3); return `<div class="pair" aria-hidden="true"><i style="--d:${d(theirs)}"></i><i style="--d:${d(ours)}"></i></div>`; };

/** `data` is what report.mjs has prepared, `files` the sizes in bytes of the files that it shows, and `tiles` how many pictures wall.avif has. */
export function front(data, { style, script, bundle, files, tiles, waiting }) {
    const all = timed(data), { usual, memory } = summary(data), same = alike(all), auto = automatic(all, data.cloud.factor), code = bundle && bundles(bundle), other = data.other.name, rate = [usual.time.k, usual.time.o].map(t => Math.round(1000 / t)), shown = data.pictures.find(p => p.id === example.id);
    const lane = (name, n, kind = "") => `<div class="lane${kind}"><div class="wall" data-n="${n}" role="img" aria-label="${n} pictures"></div><div class="count"><b class="n">${n}</b><span>${html(name)}</span>${kind ? "" : `<button type="button" id="again" hidden>Again</button>`}</div></div>`;
    const tile = (values, number, what, text) => `<div>${pair(...values)}<div class="n">${number}</div><p><b>${what}</b>${text}</p></div>`;
    return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#08080a">
<meta name="description" content="Kotsubu makes ${rate[0]} pictures a second small for the web, in a Cloudflare Worker. Try it with yours.">
<title>Kotsubu: ${rate[0]} pictures a second</title>
<link rel="preload" as="image" href="wall.avif" type="image/avif">
<style>${style}</style>
</head>
<body>
<div class="hero in">
<header><a class="brand" href="./">Kotsubu</a><nav><a href="#try">Try it</a><a href="numbers.html">Numbers</a><a href="https://github.com/cp-20/kotsubu">GitHub</a></nav></header>
<div class="title"><h1>One second.</h1><p>Each tile is a picture, made small by a Cloudflare Worker.</p></div>
<div class="race" data-tiles="${tiles}">${lane("Kotsubu", rate[0])}${lane(other, rate[1], " theirs")}</div>
</div>
<main>
<section class="same"><div class="in"><div><h2>${size(files[0])} in. ${size(files[1])} out.</h2><p>Drag to find the difference.</p><p class="by">Photo: <a href="${html(shown.page)}">${html(shown.author)}</a>, ${html(shown.license)}</p></div>
${slide({ image: `src="${example.from}" alt="${example.about}"`, size: size(files[0]), name: "Original JPEG" }, { image: `src="${example.to}" alt=""`, size: size(files[1]), name: "Kotsubu" })}</div></section>
${waits(waiting)}
<section class="dense"><div class="in">${slide({ image: `src="${dense.from}" alt="${dense.about}" loading="lazy"`, size: size(files[2]), name: "For any screen" }, { image: `src="${dense.to}" alt="" loading="lazy"`, size: size(files[3]), name: "For a sharp one" })}
<div><h2>Sharp screens need less.</h2><p>With <code>dpr: 2</code>, photos take about half the bytes.</p></div></div></section>
<section class="try in" id="try"><h2>Try <span>yours.</span></h2>
<div class="from"><label class="drop"><span><b>Drop a picture here</b><small>Nothing leaves your computer.</small></span><input type="file" accept="image/jpeg,image/png,image/webp,image/gif,image/avif,image/heic,image/heif,.heic,image/svg+xml"></label>
<div class="phone"><button type="button" data-from="${phone.url}"><img src="iphone.avif" alt="${phone.about}" loading="lazy"><b>Or this one,<br>straight from an iPhone.</b></button><a href="${phone.page}">${phone.by}</a></div></div>
<div class="result">${slide({ image: `alt="Your picture"`, size: "", name: "Yours" }, { image: `alt=""`, size: "", name: "Kotsubu" })}<div class="facts"><div><div class="n" id="less"></div><small id="what">smaller</small></div><div><div class="n" id="took"></div><small>on this computer</small></div><a id="save" download>Download</a></div></div></section>
<section class="four"><div class="in"><h2>Then we did it ${whole(all.length)} times.</h2><p class="what">The usual one, as a 360-pixel WebP:</p><div class="tiles">
${tile([usual.time.k, usual.time.o], `${times(usual.faster)}×`, "as fast", `${ms(usual.time.k)}, not ${ms(usual.time.o)}`)}
${tile(memory, fraction(memory[0] / memory[1]), "of the memory", `${size(memory[0])}, not ${size(memory[1])}`)}
${code ? tile([code.usual.gzip, code.other.gzip], fraction(code.usual.gzip / code.other.gzip), "of the code", `${size(code.usual.gzip)}, not ${size(code.other.gzip)}`) : ""}
${tile([same.bytes, 1], change(same.bytes - 1).replace(/\.\d/, ""), "file size", `at the same look${auto ? `, or ${change(auto.bytes[0] - 1).replace(/\.\d/, "")} with AVIF` : ""}`)}
</div><a class="all" href="numbers.html">All pictures and numbers</a></div></section>
<section class="use"><div class="in"><div><h2>Even on the free plan.</h2><p>The smallest file for each browser, in Workers, Node.js, Bun and Deno.</p><a class="all" href="https://github.com/cp-20/kotsubu/blob/main/docs/serve.md">How to serve pictures</a></div>
<pre><code>${html(inWorker).replace(/\*(.+?)\*/g, "<mark>$1</mark>")}</code></pre></div></section>
</main>
<footer><div class="in"><code>npm install kotsubu</code><nav><a href="compare.html">On a server</a><a href="numbers.html#list">Picture authors</a></nav></div></footer>
<script type="module">${script.replaceAll("VERSION", version)}</script>
</body>
</html>
`;
}
