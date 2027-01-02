import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, globSync, readdirSync, readFileSync, statSync } from "node:fs";
import { basename, dirname, join, relative, resolve } from "node:path";
import { test } from "node:test";

const root = resolve(import.meta.dirname, "..");
// In a folder without Git, such as a copy on another computer, everything that isn't built or downloaded
const all = (() => {
    try {
        return execFileSync("git", ["ls-files", "--cached", "--others", "--exclude-standard"], { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], maxBuffer: Infinity }).trim().split("\n");
    } catch {
        const files = readdirSync(root, { recursive: true, withFileTypes: true }).filter(entry => entry.isFile()).map(entry => relative(root, join(entry.parentPath, entry.name)));
        return files.filter(file => !/^(?:build|dist|\.git)\/|(?:^|\/)node_modules\//.test(file));
    }
})().filter(file => existsSync(join(root, file)));
const files = all.filter(file => file.endsWith(".md"));

/** The lines of a document, without those of code */
function lines(file) {
    let code = false;
    return readFileSync(join(root, file), "utf8").split("\n").map(line => {
        if (/^\s*```/.test(line)) { code = !code; return ""; }
        return code ? "" : line;
    });
}

/** The names that GitHub gives to the headings of a document */
const headings = file => lines(file).filter(line => /^#+ /.test(line)).map(line =>
    line.replace(/^#+ /, "").toLowerCase().replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/[^\p{L}\p{N}\s_-]/gu, "").trim().replace(/\s/g, "-"));

test("all rows of a table have the same number of cells", () => {
    const wrong = [];
    for (const file of files) {
        let cells = 0;
        lines(file).forEach((line, i) => {
            if (!/^\|.*\|\s*$/.test(line)) { cells = 0; return; }
            const own = line.replace(/`[^`]*`|\\\|/g, "").split("|").length - 2;
            cells ||= own;
            if (own !== cells) wrong.push(`${file}:${i + 1} has ${own} cells, the first row has ${cells}`);
        });
    }
    assert.deepEqual(wrong, []);
});

/** The npm package shows its README elsewhere, so that one has whole addresses. This is the path in the repository, if it is one. */
const ours = link => link.match(/^https:\/\/(?:github\.com\/cp-20\/kotsubu\/(?:blob|tree)|raw\.githubusercontent\.com\/cp-20\/kotsubu)\/main\/(.*)$/)?.[1];

test("links in documents lead to files and headings that exist", () => {
    const wrong = [];
    for (const file of files) lines(file).forEach((line, i) => {
        for (const [, link] of line.replace(/`[^`]*`/g, "").matchAll(/\]\(([^)\s]+)\)/g)) {
            const own = ours(link);
            if (!own && /^[a-z]+:/.test(link)) continue;
            const [path, heading] = (own ?? link).split("#"), target = own ? path : path ? join(dirname(file), path) : file;
            if (!existsSync(join(root, target))) wrong.push(`${file}:${i + 1}: ${link}`);
            else if (heading && statSync(join(root, target)).isFile() && target.endsWith(".md") && !headings(target).includes(heading)) wrong.push(`${file}:${i + 1}: no heading for ${link}`);
        }
    });
    assert.deepEqual(wrong, []);
});

/* ---- What changes with the code ---- */

const read = file => readFileSync(join(root, file), "utf8");
// Pages about the code as it is now. Others tell what was once true, such as CHANGELOG.md.
const current = files.filter(file => /^(?:docs\/|README|CONTRIBUTING)/.test(file));

test("a theorem or function that a document names is in the file that it links to", () => {
    const wrong = [];
    for (const file of current) for (const [, name, link] of lines(file).join("\n").matchAll(/\[`([\w.]+)(?:\(\))?`\]\(([^)\s#]+)\)/g)) {
        const target = ours(link) ?? join(dirname(file), link);
        if (!existsSync(join(root, target)) || !statSync(join(root, target)).isFile()) continue;
        const word = name.replaceAll(".", "\\."), text = read(target);
        // In Lean, it has to be the statement itself, and not only a place that uses it.
        const found = target.endsWith(".lean") ? new RegExp(`^(?:theorem|def|structure) ${word}(?![\\w.])`, "m") : new RegExp(`(?<!\\w)${word}(?!\\w)`);
        if (!found.test(text) && basename(target) !== name) wrong.push(`${file}: there is no ${name} in ${target}`);
    }
    assert.deepEqual(wrong, []);
});

test("docs/cards.md shows the files that npm run test:sites -- cards runs", () => {
    const page = readFileSync("docs/cards.md", "utf8");
    for (const file of ["worker.js", "server.js", "wrangler.json"]) assert(page.includes(readFileSync("examples/cards/" + file, "utf8")), file);
});

test("names in documents exist in the code", () => {
    const sources = all.filter(file => /\.(?:m?[jt]s|astro|c|cpp|h|lean|sh|json|jsonc|txt|yml)$/.test(file) && file !== "test/documents.test.mjs");
    const words = new Set(sources.flatMap(file => read(file).match(/\w+/g) ?? [])), names = new Set(all.map(file => basename(file)));
    const wrong = [];
    for (const file of current) for (const [, name] of lines(file).join("\n").matchAll(/(?<!`)`([^`\n]+)`(?!`)/g)) {
        if (/^[\w-]+\.(?:mjs|c|h|lean|sh|txt)$/.test(name)) {
            if (!names.has(name)) wrong.push(`${file}: there is no file ${name}`);
        } else if (/^[A-Za-z_][\w.]*(?:\(\))?$/.test(name)) {
            for (const word of name.match(/\w+/g)) if (!words.has(word)) wrong.push(`${file}: nothing has the name ${word}`);
        }
    }
    assert.deepEqual(wrong, []);
});

// From 0.7.0 to 0.11.0, both READMEs said that all proofs passed "for this version". They are about an older one.
test("each README names the version that the proofs are about", () => {
    const [, version] = read("docs/correctness.md").match(/\*\*The proofs are about version (\d+\.\d+\.\d+)\.\*\*/);
    for (const [file, said] of [["README.md", `proofs passed for version ${version}`], ["README.ja.md", `${version}のコードですべて通りました`]])
        assert(lines(file).join(" ").replace(/\s+/g, " ").includes(said), `${file} doesn't say "${said}"`);
});

test("the documents have the right numbers of proofs", async () => {
    const text = lines("docs/correctness.md").join(" "), number = (page, what) => Number(page.match(what)[1]), simd = read("docs/simd.md");
    // native/test/vectors.mjs checks the numbers in docs/simd.md.
    const count = [number(simd, /\n(\d+) functions of Kotsubu use SIMD/), number(simd, /#proven-for-all-samples\) \| (\d+) \|/)];
    const said = [...text.matchAll(/(\d+) of the(?:se)?\s+(\d+)\s+functions/g)].map(([, some, every]) => [Number(every), Number(some)]);
    assert(said.length, "docs/correctness.md doesn't say how many functions with SIMD have a proof");
    for (const numbers of said) assert.deepEqual(numbers, count);
    const planted = await Promise.all(globSync("native/proofs/memory/planted/*.mjs", { cwd: root }).map(file => import(join(root, file))));
    const mistakes = planted.map(list => list.default?.length ?? 0).reduce((a, b) => a + b);
    assert(mistakes > number(text, /refuse more than (\d+) mistakes/), `There are only ${mistakes} mistakes`);
});

test("both READMEs name the limit for files as often, and it's the one of the code", async () => {
    const { MAX_INPUT_BYTES } = await import("../src/errors.mjs"), limit = new RegExp(`\\b${MAX_INPUT_BYTES / 2 ** 20} ?MiB`, "g");
    const times = file => (readFileSync(join(root, file), "utf8").match(limit) ?? []).length;
    assert(times("README.md") > 1);
    // A sentence that somebody forgot to change is missing here.
    assert.equal(times("README.ja.md"), times("README.md"));
});
