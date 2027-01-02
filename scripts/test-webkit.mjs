// Older versions of WebKit, whose compilers make mistakes that src/engine/relaxed.mjs avoids. They only happen in code that runs often, so each file gets made again and again.
// node scripts/test-webkit.mjs [VERSION OF PLAYWRIGHT]...
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { extname, join } from "node:path";
import { convert } from "kotsubu";
import { heic, movie, phone, png, svg } from "../test/inputs.mjs";

// WebKit 26.0 gets AVIF files wrong on Macs, and 26.4 most formats on other computers. Both don't know relaxed SIMD.
const versions = process.argv.length > 2 ? process.argv.slice(2) : ["1.54.0", "1.59.0"];
const types = { ".mjs": "text/javascript", ".wasm": "application/wasm", ".html": "text/html" }, read = path => readFileSync(new URL("../" + path, import.meta.url));
const inputs = { drawing: png(300, 200, true), photo: png(300, 200), movie: movie(), svg, heic, phone: phone(), ...Object.fromEntries(["flower.jpg", "flower.avif", "wall.webp", "wall.avif"].map(name => [name, read("docs/" + name)])) };
const options = [{ width: 200 }, { width: 800 }, { width: 200, format: "avif" }, { width: 800, format: "avif" }, { width: 300, format: "png" }, { width: 333, format: "jpeg" }, { width: 64, lossless: true }, { width: 120, effort: "small" }, { width: 250, colors: "fine", quality: 95 }];
const right = {};
for (const [name, input] of Object.entries(inputs)) right[name] = await Promise.all(options.map(one => convert(input, one).then(({ data }) => createHash("sha256").update(data).digest("hex"), error => error.code)));

const server = createServer(({ url }, answer) => {
    const path = new URL(url, "http://localhost").pathname, name = path.slice(1);
    answer.writeHead(200, { "Content-Type": types[extname(path)] ?? "application/octet-stream" }).end(path === "/index.html" ? "<!doctype html><title>Kotsubu</title>" : inputs[name] ?? read("dist" + path));
}).listen(0, "127.0.0.1");
await new Promise(done => server.on("listening", done));

/** In the page: how many of the files are others, in each of three rounds */
async function others({ right, options }) {
    const { convert } = await import("/browser.mjs"), { knows } = await import("/engine/relaxed.mjs"), rounds = [];
    for (let round = 0; round < 3; round++) {
        const wrong = [];
        for (const [name, sums] of Object.entries(right)) {
            const input = await (await fetch("/" + name)).blob();
            for (const [i, one] of options.entries()) {
                const sum = await convert(input, one).then(({ data }) => crypto.subtle.digest("SHA-256", data)).then(sum => [...new Uint8Array(sum)].map(byte => byte.toString(16).padStart(2, "0")).join(""), error => error.code);
                if (sum !== sums[i]) wrong.push(`${name} ${JSON.stringify(one)}`);
            }
        }
        rounds.push(wrong);
    }
    return { knows: knows(), rounds };
}

for (const version of versions) {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-webkit-"));
    try {
        writeFileSync(join(folder, "package.json"), "{}");
        execFileSync("npm", ["install", "--ignore-scripts", "--no-audit", "--no-fund", "playwright-core@" + version], { cwd: folder, stdio: ["ignore", "ignore", "inherit"] });
        execFileSync("npx", ["playwright-core", "install", "webkit"], { cwd: folder, stdio: ["ignore", "ignore", "inherit"], timeout: 300_000 });
        const browser = await createRequire(join(folder, "package.json"))("playwright-core").webkit.launch(), page = await browser.newPage();
        await page.goto(`http://127.0.0.1:${server.address().port}/index.html`);
        const { knows, rounds } = await page.evaluate(others, { right, options });
        assert(!knows, `WebKit ${browser.version()} knows relaxed SIMD, so this tests nothing.`);
        assert.deepEqual(rounds, [[], [], []], `WebKit ${browser.version()}`);
        console.log(`WebKit ${browser.version()} made ${3 * options.length * Object.keys(inputs).length} files as Node.js does.`);
        await browser.close();
    } finally {
        rmSync(folder, { recursive: true, force: true });
    }
}
process.exit();
