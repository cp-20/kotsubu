// Small parts of what answers requests: names of formats and options, and originals
import assert from "node:assert/strict";
import { test } from "node:test";
import { patiently } from "../dist/engine/options.mjs";
import { named, nameOf, offer, offered } from "../dist/serve/formats.mjs";
import { quickly } from "../dist/serve/here.mjs";
import { check } from "../dist/serve/known.mjs";
import { original } from "../dist/serve/original.mjs";

const jpeg = { reads: "jpeg" }, png = { reads: "png" }, webp = { writes: "webp" }, both = { writes: ["jpeg", "baseline-jpeg"] }, wrong = { code: "INVALID_OPTIONS" };

test("each job finds its own formats, however many there are and in whatever order they came", () => {
    assert.equal(nameOf([jpeg, png, webp]), nameOf([webp, jpeg, png, jpeg]));
    // Somebody who only reads JPEG files is somebody else than who only writes them.
    assert.equal(new Set([[jpeg], [both], [jpeg, webp], [jpeg, png, webp]].map(nameOf)).size, 4);
    const sets = { some: [jpeg, webp], more: [jpeg, png, webp] };
    for (const order of [["some", "more"], ["more", "some"]]) {
        // Parts of their own, as the other order is another program
        const own = name => [...sets[name], { reads: "test-" + order.join("-") }], made = [], names = Object.fromEntries(order.map(name => [name, offer(own(name), () => { made.push(name); return { name }; })]));
        assert.deepEqual(made, []);
        for (const name of ["some", "more", "some"]) assert.equal(offered(names[name]).functions.name, name);
        // Once again changes nothing.
        offer(own("some"), () => assert.fail());
        assert.deepEqual(named(names.some, own("more")), own("more").filter(part => own("some").some(one => nameOf([one]) === nameOf([part]))));
        assert.deepEqual([offered(names.some).functions.name, made], ["some", ["some", "more"]]);
    }
    assert.throws(() => offered("<gif"), { ...wrong, message: /top level of the main module/ });
});

test("a wrong name says what to write", () => {
    const names = ["width", "height", "widths", "source", "origin", "effort"], says = (options, others) => { try { check(options, names, others); } catch (error) { assert.equal(error.code, "INVALID_OPTIONS"); return error.message; } };
    for (const fine of [undefined, {}, { width: 1, source: 2 }]) assert.equal(says(fine), undefined);
    assert.equal(says({ hieght: 1 }), "Unknown option: hieght. Did you mean height?");
    assert.equal(says({ widht: 1 }), "Unknown option: widht. Did you mean width or widths?");
    assert.equal(says({ blur: 1 }), "Unknown option: blur.");
    assert.match(says({ cacheControl: "a" }), /^The option cacheControl is gone in 0\.21\. Send the header Cache-Control with the original, .*docs\/moving\.md$/);
    for (const name of ["patience", "key", "cpuMs", "colors", "maxBytes", "strip", "heavy", "convert", "cache", "after", "objects", "each"]) assert.match(says({ [name]: undefined }), new RegExp(`^The option ${name} is gone in 0\\.21\\. [A-Z].*\\.`));
    assert.equal(says({ accept: "a" }, { accept: "Not here." }), "Not here.");
    // Names that every object has are no options.
    assert.equal(says({ toString: 1 }), "Unknown option: toString.");
});

test("without a provider, a thread that also has to answer others takes the fast effort, unless somebody has chosen one", async () => {
    const seen = [], formats = offer([{ reads: "png" }, { writes: "jpeg" }], () => ({ convert: async (_, options) => { seen.push(options.effort); } })), ask = options => quickly({ task: "convert", options, formats, open: async () => ({ body: new Uint8Array(1), size: 1 }) });
    for (const options of [patiently({ width: 5 }), patiently({ effort: "balanced" }), patiently({ effort: "small" })]) await ask(options);
    assert.deepEqual(seen, [undefined, "balanced", "small"]);
});

test("an original can be many things", async () => {
    const bytes = new Uint8Array([1, 2, 3]), all = async found => { const { status, headers, body } = original(found); return [status, headers.get("Content-Length"), headers.get("Content-Type"), body && [...new Uint8Array(await new Response(body).arrayBuffer())]]; };
    for (const nothing of [null, undefined]) assert.deepEqual(await all(nothing), [404, null, null, null]);
    for (const some of [bytes, bytes.buffer, new Uint8Array([0, 1, 2, 3, 0]).subarray(1, 4)]) assert.deepEqual(await all(some), [200, "3", null, [1, 2, 3]]);
    assert.deepEqual(await all(new Blob([bytes], { type: "image/png" })), [200, "3", "image/png", [1, 2, 3]]);
    assert.equal(original(new File([bytes], "a", { lastModified: 0 })).headers.get("Last-Modified"), null);
    assert.equal(original(new File([bytes], "a", { lastModified: 1000 })).headers.get("Last-Modified"), "Thu, 01 Jan 1970 00:00:01 GMT");
    const answer = new Response("a", { status: 403 });
    assert.equal(original(answer), answer);
    const file = { body: new Response(bytes).body, size: 3, httpEtag: '"a"', httpMetadata: { contentType: "image/jpeg", cacheControl: "max-age=5" } }, { headers } = original(file);
    assert.deepEqual(["Content-Length", "ETag", "Content-Type", "Cache-Control"].map(name => headers.get(name)), ["3", '"a"', "image/jpeg", "max-age=5"]);
    assert.deepEqual(await all({ body: new Response(bytes).body, size: 3, httpEtag: '"a"' }), [200, "3", null, [1, 2, 3]]);
    assert.throws(() => original({ size: 3, httpEtag: '"a"', body: undefined }), { ...wrong, message: /onlyIf/ });
    assert.throws(() => original(new Response("a", { status: 206 })), { ...wrong, message: /Range/ });
    for (const other of ["https://example.com/a", 1, {}, true]) assert.throws(() => original(other), wrong);
});
