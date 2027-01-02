// Websites of Astro, vinext and OpenNext, and the cards of docs/cards.md, with the packed Kotsubu. They need a few hundred packages of others, so this isn't a part of `npm test`.
// node scripts/test-sites.mjs [--newest] [astro-oldest|astro|vinext|opennext|cards]...
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { cpSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { metadata } from "kotsubu";
import sharp from "sharp";

/** Nothing newer than this gets installed, also not what these packages need. So only changes in this repository can break these tests. --newest takes whatever there is now. */
const day = "2027-01-02", next = { next: "16.5.3", react: "19.3.1", "react-dom": "19.3.1" };
/** The packages of each one. The oldest Astro is what package.json and docs/astro.md say. */
const packages = {
    "astro-oldest": { astro: "7.4.0", "@astrojs/cloudflare": "14.4.0", "@astrojs/node": "11.1.15", cf: "1.4.0" },
    astro: { astro: "7.5.8", "@astrojs/cloudflare": "15.0.1", "@astrojs/node": "11.2.3", cf: "1.4.0" },
    vinext: { ...next, vinext: "1.4.9", "react-server-dom-webpack": "19.3.1", "@vitejs/plugin-react": "6.4.0", "@vitejs/plugin-rsc": "0.5.41", vite: "8.4.6", "@cloudflare/vite-plugin": "2.2.3", cf: "1.4.0" },
    opennext: { ...next, "@opennextjs/cloudflare": "1.21.2", wrangler: "4.177.0" },
    cards: { satori: "0.67.2", "@fontsource/inter": "5.3.2", "@twemoji/svg": "15.0.0", wrangler: "4.177.0" },
};
// Some of these programs work in another way if they see that an agent has started them.
const env = Object.fromEntries(Object.entries({ ...process.env, CI: "1", ASTRO_TELEMETRY_DISABLED: "1", NEXT_TELEMETRY_DISABLED: "1", WRANGLER_SEND_METRICS: "false" }).filter(([name]) => !/^(?:AI_AGENT|CLAUDE)/.test(name)));
const root = mkdtempSync(join(tmpdir(), "kotsubu-sites-")), photo = resolve("docs/flower.jpg"), browser = "image/avif,image/webp,*/*", { width: widest } = await metadata(readFileSync(photo)), groups = new Set;
const stop = group => { groups.delete(group); try { process.kill(-group.pid, "SIGKILL"); } catch {} };
process.on("exit", () => { for (const group of groups) stop(group); rmSync(root, { recursive: true, force: true }); });

const pack = JSON.parse(execFileSync("npm", ["pack", "--ignore-scripts", "--json", "--pack-destination", root], { encoding: "utf8" }))[0].filename;
const free = () => new Promise(done => { const server = createServer().listen(0, "127.0.0.1", () => { const { port } = server.address(); server.close(() => done(port)); }); });

/** A website that runs until `check` has ended */
async function running(cwd, more, command, check, ready = "/") {
    const port = await free(), args = command.map(word => word.replace("PORT", port)), log = [], own = spawn(args[0], args.slice(1), { cwd, env: { ...env, HOST: "127.0.0.1", PORT: port, ...more }, detached: true });
    groups.add(own);
    for (const from of [own.stdout, own.stderr]) from.on("data", data => log.push(data));
    const ask = async (path, headers = { Accept: browser }) => {
        const answer = await fetch(new URL(path, `http://localhost:${port}`), { headers, redirect: "manual", signal: AbortSignal.timeout(30_000) });
        return { status: answer.status, type: answer.headers.get("Content-Type"), tag: answer.headers.get("ETag"), failed: answer.headers.get("X-Kotsubu-Error"), data: Buffer.from(await answer.arrayBuffer()) };
    };
    try {
        for (let left = 120; ; left--) try { await ask(ready); break; } catch (error) { if (!left || own.exitCode !== null) throw error; await sleep(250); }
        await check(ask, () => Buffer.concat(log).toString());
    } catch (error) {
        console.error(Buffer.concat(log).toString().slice(-5000));
        throw error;
    } finally { stop(own); }
}
const build = (cwd, more, ...command) => {
    try { return execFileSync("npx", command, { cwd, env: { ...env, ...more }, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"], timeout: 300_000 }); } catch (error) { throw new Error(`${error.stdout}\n${error.stderr}`.slice(-8000)); }
};
const addresses = (page, start) => [...new Set([...page.toString().matchAll(/[^"\s,]+/g)].map(([all]) => all.replaceAll(/&(?:amp|#38);/g, "&")).filter(all => all.startsWith(start)))];

/** Every picture of a page is a smaller one of Kotsubu, and comes from the cache the second time */
async function pictures(ask, all, width) {
    for (const address of all) {
        const first = await ask(address), size = await metadata(first.data), name = `${address}: ${first.status} ${first.type} ${first.failed}`;
        assert(first.status === 200 && first.tag && !first.failed, name);
        assert.equal(first.type, size.contentType, name);
        assert.equal(size.width, Math.min(width(new URL(address, "http://a")), widest), name);
        await sleep(50);
        // A smaller file can take the place of the first one meanwhile, but only once.
        let last = first, answer;
        for (let left = 2; left && answer?.status !== 304; left--) {
            answer = await ask(address, { Accept: browser, "If-None-Match": last.tag });
            if (answer.status === 200) { assert(answer.type === first.type && answer.data.length < last.data.length, name); last = answer; }
        }
        assert.equal(answer.status, 304, name);
    }
}
const started = "The server of Next.js is here.";
/** A picture needs nothing of Next.js that makes pages, which takes much longer than the 10 ms of a Worker on the free plan. */
const alone = async (ask, said) => {
    assert.equal((await ask("/_next/image?url=%2Fphoto.jpg&w=750&q=75")).type, "image/avif");
    await sleep(500);
    assert(!said().includes(started), "A picture has started the server of Next.js.");
    await ask("/");
    await sleep(500);
    assert(said().includes(started), "Nobody knows whether the server of Next.js has started.");
};
const nextPictures = async ask => {
    const page = await ask("/"), all = addresses(page.data, "/_next/image?");
    assert(page.status === 200 && all.length > 5, page.data.toString());
    // The one with a width that the middleware of vinext refuses is below.
    await pictures(ask, all.filter(one => !one.includes("w=384")), url => Number(url.searchParams.get("w")));
    const address = "/_next/image?url=%2Fphoto.jpg&w=640&q=75";
    assert.deepEqual([(await ask(address)).type, (await ask(address, { Accept: "image/webp" })).type, (await ask(address, { Accept: "*/*" })).type], ["image/avif", "image/webp", "image/jpeg"]);
    for (const wrong of ["/_next/image?url=%2Fphoto.jpg&w=641&q=75", "/_next/image?url=https%3A%2F%2Fexample.com%2Fa.jpg&w=640&q=75", "/_next/image?w=640&q=75"]) assert.equal((await ask(wrong)).status, 400, wrong);
};
const checks = {
    async astro(cwd) {
        cpSync(photo, join(cwd, "src/assets/photo.jpg"));
        for (const [adapter, command] of [["node", ["node", "dist/server/entry.mjs"]], ["cloudflare", ["npx", "astro", "preview", "--port", "PORT"]]]) {
            const more = { ADAPTER: adapter };
            rmSync(join(cwd, "node_modules/.astro"), { recursive: true, force: true });
            const said = build(cwd, more, "astro", "build");
            assert.match(said, /fit="fill" doesn't stretch/);
            assert.doesNotMatch(said, /Durable Object/);
            await running(cwd, more, command, async ask => {
                const built = addresses((await ask("/")).data, "/_astro/"), sizes = [];
                for (const one of built.filter(one => !one.endsWith(".svg"))) { const answer = await ask(one), size = await metadata(answer.data); assert.equal(answer.status, 200, one); sizes.push(`${size.format} ${size.width}x${size.height}`); }
                for (const right of ["webp 320", "webp 300x100", "avif 160", "avif 240", "webp 160", "webp 240"]) assert(sizes.some(size => size.startsWith(right)), `${right} isn't one of ${sizes}`);
                const now = addresses((await ask("/now")).data, "/_image?"), drawing = now.find(one => one.includes("f=svg"));
                // fit="fill" keeps the shape, so that one isn't as wide as it says.
                await pictures(ask, now.filter(one => one !== drawing && !one.includes("fit=fill")), url => Number(url.searchParams.get("w")));
                assert.match((await ask(drawing)).data.toString(), /<svg/);
                assert.equal((await ask("/_image?href=https%3A%2F%2Fexample.com%2Fa.jpg&w=9&h=9&f=webp")).status, 403);
                const secret = now.find(one => one.includes("w=160")).replace("w=160", "w=161");
                assert.deepEqual([(await ask(secret, { Cookie: "me=1" })).status, (await ask(secret)).status], [200, 401]);
            });
        }
    },
    async vinext(cwd) {
        const page = join(cwd, "app/page.js");
        writeFileSync(page, `${readFileSync(page)}\nconsole.log(${JSON.stringify(started)});\n`);
        build(cwd, {}, "vinext", "build");
        await running(cwd, {}, ["npx", "vite", "preview", "--port", "PORT"], async (ask, said) => {
            await alone(ask, said);
            await nextPictures(ask);
            assert.equal((await ask("/_next/image?url=%2Fphoto.jpg&w=384&q=75")).status, 401);
        }, "/photo.jpg");
    },
    async cards(cwd) {
        for (const command of [["node", "server.js"], ["npx", "wrangler", "dev", "--port", "PORT", "--inspector-port", String(await free())]])
            await running(cwd, {}, command, async ask => {
                const [hello, smaller] = [await ask("/cards/hello.png"), await ask("/cards/smaller.png")];
                for (const one of [hello, smaller]) {
                    assert(one.status === 200 && !one.failed, `${one.status} ${one.failed}`);
                    const { format, width, height } = await metadata(one.data);
                    assert.deepEqual([one.type, format, width, height], ["image/png", "png", 1200, 630]);
                    // There is a title on it: without one, both would be the same.
                    assert(one.data.length > 9000, `${one.data.length} bytes`);
                }
                assert(!hello.data.equals(smaller.data));
                // The hand of server.js is an SVG file inside of that of Satori, and nothing else on the card has its color.
                if (command[0] === "node") {
                    const pixels = await sharp(hello.data).removeAlpha().raw().toBuffer();
                    assert(Array.from({ length: pixels.length / 3 }, (_, i) => pixels.readUIntBE(3 * i, 3)).filter(color => color === 0xffdc5d).length > 500, "The emoji is missing.");
                }
                assert.equal((await ask("/cards/nobody.png")).status, 404);
            }, "/cards/nobody.png");
    },
    async opennext(cwd) {
        build(cwd, {}, "opennextjs-cloudflare", "build");
        const server = join(cwd, ".open-next/server-functions/default/handler.mjs");
        writeFileSync(server, `console.log(${JSON.stringify(started)});\n${readFileSync(server)}`);
        await running(cwd, {}, ["npx", "wrangler", "dev", "--port", "PORT", "--inspector-port", String(await free())], async (ask, said) => { await alone(ask, said); await nextPictures(ask); }, "/photo.jpg");
    },
};

const newest = process.argv.includes("--newest"), names = process.argv.slice(2).filter(name => name !== "--newest");
for (const name of names.length ? names : Object.keys(packages)) {
    assert(packages[name], `${name} is none of ${Object.keys(packages).join(", ")}.`);
    const kind = name.split("-")[0], cwd = join(root, name), start = Date.now();
    cpSync(kind === "cards" ? "examples/cards" : `test/sites/${kind}`, cwd, { recursive: true });
    if (existsSync(join(cwd, "app"))) for (const to of ["app/photo.jpg", "public/photo.jpg"]) cpSync(photo, join(cwd, to));
    writeFileSync(join(cwd, "package.json"), JSON.stringify({ name: "my-site", private: true, type: "module", scripts: { build: "next build" }, dependencies: { ...newest ? Object.fromEntries(Object.keys(packages[name]).map(one => [one, "latest"])) : packages[name], kotsubu: "file:../" + pack } }));
    execFileSync("npm", ["install", "--ignore-scripts", "--no-audit", "--no-fund", ...newest ? [] : ["--before", day]], { cwd, env, stdio: ["ignore", "ignore", "inherit"] });
    const versions = Object.keys(packages[name]).map(one => `${one} ${JSON.parse(readFileSync(join(cwd, "node_modules", one, "package.json"), "utf8")).version}`);
    console.log(`${name}: ${versions.join(", ")}, installed in ${Math.round((Date.now() - start) / 1000)} s`);
    await checks[kind](cwd);
    console.log(`${name} passed after ${Math.round((Date.now() - start) / 1000)} s`);
}
