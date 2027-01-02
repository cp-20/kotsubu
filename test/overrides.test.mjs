// The Workers of our tests replace methods of the Durable Object, for example to have no time for a second file. If that method gets another name, nothing calls the
// replacement any more, and the test goes on without it. That happened in 0.21.0, and nobody saw it until a computer was slow.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

test("what a test replaces still exists", () => {
    const real = new Set([...readFileSync("src/providers/cloudflare/images.mjs", "utf8").matchAll(/^ {4}(?:async )?(\w+)\(/gm)].map(([, name]) => name)), used = [];
    for (const file of readdirSync("test", { recursive: true }).filter(name => name.endsWith(".mjs"))) {
        const text = readFileSync(`test/${file}`, "utf8");
        if (/extends [\w.]*(?:Images|Objects|Pictures|Entry|Made)\b/.test(text)) for (const [, name] of text.matchAll(/super\.(\w+)\(/g)) used.push([file, name]);
    }
    assert(used.length > 9, `only ${used.length}`);
    assert.deepEqual(used.filter(([, name]) => !real.has(name)), []);
});
