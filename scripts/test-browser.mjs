// kotsubu/browser in real browsers, without and with bundlers. They need some packages of others and a browser, so this isn't a part of `npm test`.
// node scripts/test-browser.mjs [--newest] [chromium|firefox|webkit|safari] [plain|cdn|csp|esbuild|webpack|vite|vite-dev]...
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { once } from "node:events";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, extname, join } from "node:path";
import { setTimeout as sleep } from "node:timers/promises";
import { convert } from "kotsubu";
import sharp from "sharp";
import { movie, png } from "../test/inputs.mjs";

/** Nothing newer than this gets installed, also not what these packages need. --newest takes whatever there is now. */
const day = "2027-01-02", packages = { playwright: "1.66.1", esbuild: "0.28.2", vite: "8.4.6", webpack: "5.114.5", "webpack-cli": "8.0.0" };
const given = process.argv.slice(2), newest = given.includes("--newest"), which = given.find(name => /^(?:chromium|firefox|webkit|safari)$/.test(name)) ?? "chromium", names = given.filter(name => name !== "--newest" && name !== which);
const root = mkdtempSync(join(tmpdir(), "kotsubu-browser-")), run = (...command) => execFileSync("npx", command, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"], timeout: 300_000 });
const write = (path, text) => { mkdirSync(dirname(join(root, path)), { recursive: true }); writeFileSync(join(root, path), text); };
const ends = [];
process.on("exit", () => { for (const end of ends) end(); rmSync(root, { recursive: true, force: true }); });

const pack = JSON.parse(execFileSync("npm", ["pack", "--ignore-scripts", "--json", "--pack-destination", root], { encoding: "utf8" }))[0].filename;
write("package.json", JSON.stringify({ private: true, type: "module", dependencies: { ...newest ? Object.fromEntries(Object.keys(packages).map(name => [name, "latest"])) : packages, kotsubu: "file:" + pack } }));
execFileSync("npm", ["install", "--ignore-scripts", "--no-audit", "--no-fund", ...newest ? [] : ["--before", day]], { cwd: root, stdio: ["ignore", "ignore", "inherit"] });
if (!process.env.CHANNEL && which !== "safari") run("playwright", "install", ...which === "chromium" ? ["--only-shell"] : [], which);

// Only a JPEG file can have more than 32 MiB.
const width = 6000, height = 4500, large = await sharp(Buffer.alloc(3 * width * height, Buffer.alloc(1_000_003).map((_, i) => i * i % 251)), { raw: { width, height, channels: 3 } }).jpeg({ quality: 99 }).toBuffer();
assert(large.length > 33 << 20);
const film = movie(), options = { width: 300 }, drawing = png(300, 200, true), sum = bytes => createHash("sha256").update(bytes).digest("hex");
const right = { film: sum((await convert(film, options)).data), large: sum((await convert(large, options)).data), drawing: sum((await convert(drawing, { format: "avif" })).data), error: await convert(new Uint8Array(20)).catch(error => error.code) };
const page = from => `import { convert, KotsubuError } from ${JSON.stringify(from)};
const sum = async bytes => [...new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))].map(one => one.toString(16).padStart(2, "0")).join("");
let threads = 0;
window.Worker = class extends Worker {
    constructor(...all) {
        super(...all);
        this.addEventListener("message", ({ data }) => { if (data.ready) threads++; });
    }
};
window.results = async () => {
    const [film, drawing, large] = await Promise.all(["film.gif", "drawing.png", "large.jpg"].map(async name => (await fetch("/" + name)).blob()));
    let longest = 0, last = performance.now();
    const clock = setInterval(() => { longest = Math.max(longest, performance.now() - last); last = performance.now(); }, 1);
    const all = [await convert(film, ${JSON.stringify(options)}), await convert(drawing, { format: "avif" }), await convert(new File([large], "large.jpg"), ${JSON.stringify(options)})];
    clearInterval(clock);
    return { film: await sum(all[0].data), drawing: await sum(all[1].data), large: await sum(all[2].data), error: await convert(new Uint8Array(20)).catch(error => error instanceof KotsubuError && error.code), longest, threads };
};`;
const html = file => `<!doctype html><meta charset="utf-8"><title>Kotsubu</title><script type="module" src="${file}"></script>`;
write("main.js", page("kotsubu/browser"));
// Bundlers take the same one for this name.
write("short.js", page("kotsubu"));
for (const folder of ["public", "plain", "cdn", "esbuild", "webpack"]) { write(folder + "/film.gif", film); write(folder + "/large.jpg", large); write(folder + "/drawing.png", drawing); }

const types = { ".html": "text/html", ".js": "text/javascript", ".mjs": "text/javascript", ".wasm": "application/wasm", ".gif": "image/gif", ".jpg": "image/jpeg", ".png": "image/png" };
/** The files of a folder, as a website */
const site = (folder, headers) => new Promise(done => {
    const server = createServer(({ url }, answer) => {
        const path = new URL(url, "http://localhost").pathname.replace(/\/$/, "/index.html");
        try {
            const file = readFileSync(join(root, folder, path));
            answer.writeHead(200, { "Content-Type": types[extname(path)] ?? "application/octet-stream", "Access-Control-Allow-Origin": "*", ...headers }).end(file);
        } catch { answer.writeHead(404).end(); }
    }).listen(0, "127.0.0.1", () => { ends.push(() => server.close()); done(`http://127.0.0.1:${server.address().port}`); });
});
/** Without a bundler: all files of the package are on the website. */
function copied(folder, from = "/kotsubu/browser.mjs") {
    cpSync(join(root, "node_modules/kotsubu/dist"), join(root, folder, "kotsubu"), { recursive: true });
    write(folder + "/main.js", page(from));
    write(folder + "/index.html", html("/main.js"));
}
const cases = {
    plain() { copied("plain"); return site("plain"); },
    async cdn() {
        write("cdn/main.js", page(await site("node_modules/kotsubu/dist") + "/browser.mjs"));
        write("cdn/index.html", html("/main.js"));
        return site("cdn");
    },
    csp() { copied("plain"); return site("plain", { "Content-Security-Policy": "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'none'" }); },
    esbuild() {
        copied("esbuild");
        write("in.js", page("/kotsubu/browser.mjs"));
        run("esbuild", "in.js", "--bundle", "--format=esm", "--external:/kotsubu/*", "--outfile=esbuild/main.js", "--allow-overwrite", "--log-level=warning");
        return site("esbuild");
    },
    webpack() {
        write("webpack/index.html", html("/main.js"));
        run("webpack", "--mode=production", "--entry=./main.js", "--output-path=" + join(root, "webpack"), "--no-performance");
        return site("webpack");
    },
    vite() {
        write("index.html", html("/short.js"));
        run("vite", "build", "--outDir", "vite", "--logLevel", "warn");
        return site("vite");
    },
    "vite-dev": () => new Promise((done, failed) => {
        write("index.html", html("/short.js"));
        const own = spawn("npx", ["vite", "--host", "127.0.0.1"], { cwd: root, detached: true, env: { ...process.env, NO_COLOR: "1" } });
        ends.push(() => { try { process.kill(-own.pid, "SIGKILL"); } catch {} });
        let said = "";
        own.stdout.on("data", data => { const [address] = (said += data).match(/http:\/\/127\.0\.0\.1:\d+/) ?? []; if (address) done(address); });
        own.on("exit", () => failed(new Error(said)));
    }),
};

/** Opens a page in one of the browsers that Playwright brings, and gives its results. */
async function byPlaywright() {
    const browser = await createRequire(join(root, "package.json"))("playwright")[which].launch({ channel: process.env.CHANNEL });
    ends.push(() => browser.close());
    return [browser.version(), async (address, said) => {
        const tab = await browser.newPage();
        tab.on("pageerror", error => said.push(String(error))).on("console", message => said.push(message.text())).on("response", answer => answer.status() > 399 && said.push(`${answer.status()} ${answer.url()}`));
        await tab.goto(address);
        await tab.waitForFunction("window.results", null, { timeout: 30_000 });
        const got = await tab.evaluate(() => window.results());
        await tab.close();
        return got;
    }];
}
/** Asks the driver of Safari for something, and gives its answer. */
async function ask(path, body) {
    const answer = await fetch("http://127.0.0.1:4444/session" + path, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body), signal: AbortSignal.timeout(400_000) }), { value } = await answer.json();
    if (!answer.ok) throw Object.assign(new Error(JSON.stringify(value)), { code: value.error });
    return value;
}
/** Starts Safari. Machines of GitHub sometimes don't get it to start in time, so there it gets three tries. Nowhere else, because this closes Safari with everything that is open in it. */
async function startSafari(tries = process.env.GITHUB_ACTIONS ? 3 : 1) {
    const driver = spawn("safaridriver", ["-p", "4444"], { stdio: "ignore" }), ended = once(driver, "exit");
    ends.push(() => driver.kill());
    // It takes some seconds until it answers.
    for (let left = 60; !await fetch("http://127.0.0.1:4444/status").catch(() => false); left--) {
        assert(left, "safaridriver doesn't answer.");
        await sleep(500);
    }
    try {
        return await ask("", { capabilities: { alwaysMatch: { browserName: "safari" } } });
    } catch (error) {
        if (error.code !== "session not created" || tries === 1) throw error;
        console.log(`Safari didn't start, so it gets another try. ${error.message}`);
    }
    driver.kill();
    await ended;
    // This succeeds as long as there is a Safari. One that hangs doesn't end by itself.
    for (let left = 20; left && !spawnSync("killall", [left > 10 ? "-TERM" : "-KILL", "Safari"]).status; left--) await sleep(500);
    return startSafari(tries - 1);
}
/** The same in the real Safari, on a Mac where somebody has called `sudo safaridriver --enable` */
async function bySafari() {
    const { sessionId, capabilities } = await startSafari();
    await ask(`/${sessionId}/timeouts`, { script: 120_000 });
    return [capabilities.browserVersion, async address => {
        await ask(`/${sessionId}/url`, { url: address });
        const got = await ask(`/${sessionId}/execute/async`, { args: [], script: "const done = arguments[0], go = () => window.results ? window.results().then(done, error => done({ failed: String(error) })) : setTimeout(go, 50); go();" });
        if (got.failed) throw new Error(got.failed);
        return got;
    }];
}

const [version, results] = await (which === "safari" ? bySafari : byPlaywright)();
console.log(`${which} ${version}`);
for (const name of names.length ? names : Object.keys(cases)) {
    assert(cases[name], `${name} is none of ${Object.keys(cases).join(", ")}.`);
    const said = [], { longest, threads, ...got } = await Promise.race([cases[name]().then(address => results(address, said)), sleep(120_000).then(() => { throw new Error("no result"); })]).catch(error => { throw new Error(`${name}: ${error.message}\n${said.join("\n")}`); });
    assert.deepEqual(got, right, `${name}\n${said.join("\n")}`);
    // Where nothing forbids them, it's the threads that work.
    assert(name === "csp" ? !threads : threads, `${name}: ${threads} threads\n${said.join("\n")}`);
    console.log(`${name} passed with ${threads} threads. The page stood still for ${longest.toFixed(0)} ms at most.`);
}
process.exit();
