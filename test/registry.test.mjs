import assert from "node:assert/strict";
import { test } from "node:test";
import { createHash } from "node:crypto";
import { verifyPublished } from "../scripts/verify-published.mjs";

const version = "1.2.3";
const file = Buffer.from("local tarball");
const tarball = "https://registry.npmjs.org/kotsubu/-/kotsubu-1.2.3.tgz";
const integrity = "sha512-" + createHash("sha512").update(file).digest("base64");
const ready = {
    "dist-tags": { latest: version },
    versions: { [version]: { dist: { tarball, integrity } } },
};

function attempt(...responses) {
    const calls = [];
    const check = verifyPublished({
        version, file, attempts: responses.length, pause: async () => {},
        request: async url => {
            calls.push(url);
            const result = responses.shift();
            if (result instanceof Error) throw result;
            return result;
        },
    });
    return { check, calls };
}

test("wait for the version, latest tag and matching archive after npm accepts a publish", async () => {
    const placeholder = { "dist-tags": { latest: "0.0.0-stage" }, versions: {} };
    const oldTag = { ...ready, "dist-tags": { latest: "1.2.2" } };
    const { check, calls } = attempt(
        new Error("temporary connection error"), new Response(null, { status: 503 }),
        Response.json(placeholder), Response.json(oldTag),
        Response.json(ready), new Response(null, { status: 404 }),
        Response.json(ready), new Response(file),
    );
    await check;
    assert.equal(calls.length, 8);
    assert.equal(calls.filter(url => url === tarball).length, 2);
});

const interrupted = status => new Response(new ReadableStream({
    start(controller) { controller.error(new TypeError("connection closed")); },
}), { status });

test("retry if the connection ends while reading metadata or the tarball", async () => {
    const { check, calls } = attempt(interrupted(), Response.json(ready), interrupted(), Response.json(ready), new Response(file));
    await check;
    assert.equal(calls.length, 5);
});

test("a broken error response still has its HTTP status", async () => {
    await attempt(interrupted(503), Response.json(ready), new Response(file)).check;
    await assert.rejects(attempt(interrupted(403)).check, /HTTP 403/);
});

test("leave time in the 90-minute job even if both reads take their full timeout", async t => {
    let elapsed = 0;
    t.mock.method(AbortSignal, "timeout", ms => { elapsed += ms; });
    await assert.rejects(verifyPublished({
        version, file, pause: async ms => { elapsed += ms; },
        request: async url => url === tarball ? new Response(null, { status: 503 }) : Response.json(ready),
    }), /unconfirmed/);
    assert(elapsed < 90 * 60000, Math.ceil(elapsed / 60000) + " minutes before setup");
});

test("fail on a different published archive or on missing registry confirmation", async () => {
    const incorrect = { ...ready, versions: { [version]: { dist: { tarball, integrity: "different" } } } };
    await assert.rejects(attempt(Response.json(incorrect)).check, /integrity/);
    await assert.rejects(attempt(Response.json(ready), new Response("other")).check, /bytes/);
    await assert.rejects(attempt(new Response(null, { status: 404 })).check, /unconfirmed/);
    await assert.rejects(attempt(new Response(null, { status: 401 })).check, /401/);
});
