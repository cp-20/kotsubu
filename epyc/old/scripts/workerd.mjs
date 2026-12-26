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
    try {
        execFileSync(cli, ["deploy", "--dry-run", "--outdir", root, "--config", "wrangler.json"], {
            cwd, encoding: "utf8", stdio: "pipe",
            env: { ...process.env, WRANGLER_SEND_METRICS: "false", CI: "1" },
        });
    } catch (error) {
        throw new Error(error.stdout + "\n" + error.stderr, { cause: error });
    }
    const names = readdirSync(root).filter(name => /\.(?:m?js|wasm)$/.test(name));
    const js = names.filter(name => name.endsWith("js"));
    if (js.length !== 1) throw new Error("Unexpected Wrangler output: " + names.join(", "));
    const modules = [js[0], ...names.filter(name => name.endsWith(".wasm")).sort()].map(name => ({
        type: name.endsWith(".wasm") ? "CompiledWasm" : "ESModule", path: join(root, name),
    }));
    const parts = modules.map(({ path }) => {
        const bytes = readFileSync(path);
        return { name: basename(path), bytes: bytes.length, gzip: gzipSync(bytes).length };
    });
    return {
        root, modules, parts,
        bytes: parts.reduce((sum, mod) => sum + mod.bytes, 0),
        gzip: parts.reduce((sum, mod) => sum + mod.gzip, 0),
    };
}

export function worker({ root, modules }, more = {}) {
    return new Miniflare(convertV4MiniflareOptions({ compatibilityDate, modulesRoot: root, modules, ...more }));
}
