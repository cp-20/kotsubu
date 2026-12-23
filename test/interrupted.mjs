// What a request does after another one in the same isolate was stopped.
// Run by interrupted.test.mjs: node interrupted.mjs CASE
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { setFlagsFromString } from "node:v8";
import { Script } from "node:vm";
import { createAPI } from "../dist/api.mjs";
import { instantiate } from "../dist/engine/modules.mjs";
import rasterFactory from "../dist/wasm/raster.mjs";
import { png, stream } from "./inputs.mjs";

// A Worker request ends at its CPU limit without an exception, and the
// isolate serves the next one. The timeout of a script does the same to the
// promises that continue inside of it.
setFlagsFromString("--allow-natives-syntax");
const microtasks = new Script("%PerformMicrotaskCheckpoint()");

function interrupt(start) {
    return new Promise((resolve, reject) => setImmediate(() => {
        const settled = () => reject(new Error("The request was not interrupted."));
        start().then(settled, settled);
        try {
            microtasks.runInThisContext({ timeout: 200 });
            settled();
        } catch (error) {
            assert.equal(error.code, "ERR_SCRIPT_EXECUTION_TIMEOUT");
            resolve();
        }
    }));
}

// The lite entry for Workers, with functions that never return on demand.
const raster = new WebAssembly.Module(readFileSync(new URL("../dist/wasm/raster.wasm", import.meta.url)));
const state = { instances: 0, endless: undefined };
const { convert, optimize } = createAPI({
    async core() {
        const v = await instantiate(rasterFactory, raster);
        while (state.endless === "core");
        for (const name of ["_proxy_convert", "_flow_push"]) {
            const run = v[name];
            v[name] = (...args) => {
                while (state.endless === name);
                return run(...args);
            };
        }
        state.instances++;
        return v;
    },
});

const cases = {
    async convert() {
        const image = png(), bounds = { width: 20 };
        const expected = await convert(image, bounds);
        for (let i = 0; i < 3; i++) {
            state.endless = "_proxy_convert";
            await interrupt(() => convert(image, bounds));
        }
        state.endless = undefined;
        assert.deepEqual(await convert(image, bounds), expected);
        assert.equal(state.instances, 4);
        await convert(image, bounds);
        assert.equal(state.instances, 4);
    },
    async load() {
        state.endless = "core";
        await interrupt(() => convert(png()));
        state.endless = undefined;
        assert.equal((await convert(png())).width, 60);
    },
    async stream() {
        const image = png(384, 320, true), bounds = { width: 96, height: 96 };
        const expected = await optimize(image, bounds);
        let now = 0;
        Date.now = () => now += 5;
        state.endless = "_flow_push";
        await interrupt(() => optimize(stream(image, 8192), bounds));
        state.endless = undefined;
        assert.deepEqual(await optimize(stream(image, 8192), bounds), expected);
        assert.equal(state.instances, 2);
    },
};
await cases[process.argv[2]]();
console.log("passed");
