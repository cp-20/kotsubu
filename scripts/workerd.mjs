import { execFileSync } from "node:child_process";
import { readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { basename, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { Miniflare, convertV4MiniflareOptions } from "miniflare";

const cli = fileURLToPath(new URL("../node_modules/.bin/wrangler", import.meta.url));
export const compatibilityDate = "2026-09-01";

export function bundle(dir, main = "index.mjs") {
    const cwd = resolve(dir);
    const root = join(cwd, "bundle");
    rmSync(root, { recursive: true, force: true });
    writeFileSync(join(cwd, "wrangler.json"), JSON.stringify({
        name: "kotsubu-check", main, compatibility_date: compatibilityDate, minify: true,
    }));
    let said;
    try {
        said = execFileSync(cli, ["deploy", "--dry-run", "--outdir", root, "--config", "wrangler.json"], {
            cwd, encoding: "utf8", stdio: "pipe",
            env: { ...process.env, WRANGLER_SEND_METRICS: "false", CI: "1" },
        });
    } catch (error) {
        throw new Error(error.stdout + "\n" + error.stderr, { cause: error });
    }
    // The size that counts for Cloudflare's limits
    const [, bytes, gzip] = said.match(/Total Upload: ([\d.]+) KiB \/ gzip: ([\d.]+) KiB/) ?? [];
    if (!gzip) throw new Error("Wrangler does not say how large the Worker is: " + said);
    const names = readdirSync(root).filter(name => /\.(?:m?js|wasm)$/.test(name));
    const js = names.filter(name => name.endsWith("js"));
    if (js.length !== 1) throw new Error("Unexpected Wrangler output: " + names.join(", "));
    // Without the hash in front, so the order only depends on the names
    const plain = name => name.replace(/^[0-9a-f]{40}-/, "");
    const wasm = names.filter(name => name.endsWith(".wasm")).sort((a, b) => plain(a) < plain(b) ? -1 : 1);
    const modules = [js[0], ...wasm].map(name => ({
        type: name.endsWith(".wasm") ? "CompiledWasm" : "ESModule", path: join(root, name),
    }));
    const contents = modules.map(({ path }) => readFileSync(path));
    const parts = contents.map((bytes, i) => ({ name: basename(modules[i].path), bytes: bytes.length, gzip: gzipSync(bytes).length }));
    // Wrangler compresses all modules as one, but their order changes from run to run, and the size with it by up to 0.2 %.
    const packed = gzipSync(Buffer.concat(contents)).length;
    if (Math.abs(packed / 1024 / gzip - 1) > .01) throw new Error(`Wrangler counts ${gzip} KiB after gzip, and we ${packed / 1024}`);
    return {
        root, modules, parts, upload: { bytes: Math.round(bytes * 1024), gzip: packed },
        bytes: parts.reduce((sum, mod) => sum + mod.bytes, 0),
        gzip: parts.reduce((sum, mod) => sum + mod.gzip, 0),
    };
}

export function worker({ root, modules }, more = {}) {
    return new Miniflare(convertV4MiniflareOptions({ compatibilityDate, modulesRoot: root, modules, ...more }));
}
