import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, statSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { test } from "node:test";

const root = resolve(import.meta.dirname, "..");
// In a folder without Git, such as a copy on another computer, everything that isn't built or downloaded
const files = (() => {
    try {
        return execFileSync("git", ["ls-files", "*.md"], { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }).trim().split("\n");
    } catch {
        const list = "find . -name '*.md' -not -path '*/node_modules/*' -not -path './build/*' -not -path './dist/*'";
        return execFileSync("sh", ["-c", list], { cwd: root, encoding: "utf8" }).trim().split("\n");
    }
})();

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

test("links in documents lead to files and headings that exist", () => {
    const wrong = [];
    for (const file of files) lines(file).forEach((line, i) => {
        for (const [, link] of line.replace(/`[^`]*`/g, "").matchAll(/\]\(([^)\s]+)\)/g)) {
            if (/^[a-z]+:/.test(link)) continue;
            const [path, heading] = link.split("#"), target = path ? join(dirname(file), path) : file;
            if (!existsSync(join(root, target))) wrong.push(`${file}:${i + 1}: ${link}`);
            else if (heading && statSync(join(root, target)).isFile() && target.endsWith(".md") && !headings(target).includes(heading)) wrong.push(`${file}:${i + 1}: no heading for ${link}`);
        }
    });
    assert.deepEqual(wrong, []);
});
