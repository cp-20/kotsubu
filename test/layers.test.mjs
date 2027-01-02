// The package has four layers, and each of them only knows those before it: a conversion knows nothing of requests, and what answers requests doesn't know where it runs
import assert from "node:assert/strict";
import { globSync, readFileSync } from "node:fs";
import { dirname, join, normalize } from "node:path";
import { test } from "node:test";

const root = join(import.meta.dirname, "..");
const layers = [
    { name: "conversions", folders: ["engine", "parts"], files: ["api", "errors", "index", "node", "worker", ...["lite", "webp", "avif", "custom"].flatMap(name => [name, `${name}-node`, `${name}-worker`])] },
    { name: "answers", folders: ["serve"], files: ["serve"] },
    { name: "providers", folders: ["providers"], files: ["cloudflare", "nodejs", "browser"] },
    { name: "frameworks", folders: ["frameworks"], files: ["astro", "vinext", "opennext"] },
];
/** What one file may know although the others of its layer may not, with the reason */
const known = {
    "engine/node.mjs": ["node:fs/promises"], // It reads the modules.
    "cloudflare.mjs": ["frameworks/binding.mjs"], // imagesBinding() is still a part of this entry point.
};
const layerOf = file => layers.findIndex(({ folders, files }) => file.includes("/") ? folders.includes(file.split("/")[0]) : files.includes(file.replace(/\.(?:d\.mts|mjs)$/, "")));

/** Everything that is wrong with these files, which are texts by their names in src/ */
function problems(files) {
    const wrong = [];
    for (const [file, text] of Object.entries(files)) {
        const own = layerOf(file), code = text.replace(/^\s*(?:\/\/|\/?\*).*$/gm, "");
        if (own < 0) { wrong.push(`${file} is in no layer`); continue; }
        for (const [, name] of code.matchAll(/(?:\bfrom|\bimport|new URL)\s*\(?\s*["`]([^"`]+)["`]/g)) {
            if (known[file]?.includes(name.startsWith(".") ? join(dirname(file), name) : name) || /^\.\.?\/package\.json$|^\.\.\/\$/.test(name)) continue;
            // All modules are in one folder. They come there when the package is put together.
            if (/\.wasm$|\/wasm\/$/.test(name)) { if (!/^wasm\/[\w-]*(?:\.wasm)?$/.test(normalize(join(dirname(file), name)))) wrong.push(`${file} looks for ${name}`); continue; }
            if (!name.startsWith(".")) { if (own < 2 && /^[\w@]/.test(name) && !/^(?:data|blob|https?):/.test(name)) wrong.push(`${file} needs ${name}`); continue; }
            const other = normalize(join(dirname(file), name)), layer = layerOf(other);
            if (layer < 0) wrong.push(`${file} needs ${other}, which is in no layer`);
            else if (layer > own) wrong.push(`${file} (${layers[own].name}) needs ${other} (${layers[layer].name})`);
            // What several providers need is in providers/threads/.
            const [from, to] = [file, other].map(name => /^providers\/(\w+)\//.exec(name)?.[1]);
            if (from && to && from !== to && to !== "threads") wrong.push(`${file} needs another provider: ${other}`);
        }
    }
    return wrong;
}

test("no layer knows one that comes after it", () => {
    const files = Object.fromEntries(globSync("**/*.{mjs,d.mts}", { cwd: join(root, "src") }).map(file => [file.replaceAll("\\", "/"), readFileSync(join(root, "src", file), "utf8")]));
    assert(Object.keys(files).length > 100);
    assert.deepEqual(problems(files), []);
});

test("this test sees what it should", () => {
    for (const [file, text, right] of [
        ["engine/a.mjs", 'import { b } from "../serve/b.mjs";', /conversions.*answers/], ["api.mjs", 'const b = await import("./cloudflare.mjs");', /conversions.*providers/], ["serve/a.mjs", 'import b from "../providers/node/b.mjs";', /answers.*providers/],
        ["serve/a.mjs", 'import { env } from "cloudflare:workers";', /cloudflare:workers/], ["engine/a.mjs", 'import "node:fs";', /node:fs/], ["providers/node/a.mjs", 'new Worker(new URL("../../frameworks/b.mjs", import.meta.url));', /providers.*frameworks/],
        ["providers/node/a.mjs", 'export { b } from "../cloudflare/b.mjs";', /another provider/], ["providers/browser/a.mjs", 'new URL("../wasm/b.wasm", import.meta.url)', /looks for/], ["new/a.mjs", "", /no layer/], ["new.mjs", "", /no layer/], ["serve/a.d.mts", 'import type { B } from "../cloudflare.mjs";', /answers.*providers/],
    ]) assert.match(problems({ [file]: text }).join(), right, file + text);
    for (const [file, text] of [["providers/node/a.mjs", 'import b from "../threads/b.mjs"; import c from "node:fs"; import d from "../../serve/d.mjs";'], ["serve/a.mjs", '// import b from "../cloudflare.mjs"\nimport c from "../engine/c.mjs";'], ["frameworks/a.mjs", 'import b from "kotsubu/nodejs"; import c from "../cloudflare.mjs";']]) assert.deepEqual(problems({ [file]: text }), []);
});
