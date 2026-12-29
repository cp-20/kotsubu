import assert from "node:assert/strict";
import { test } from "node:test";
import { pour } from "./grains.mjs";

/** A canvas that counts the grains of each color, and a clock that a test can turn */
function stage({ calm = false } = {}) {
    const frames = [], state = { drawn: {}, clock: null, press: null };
    Object.assign(globalThis, { matchMedia: () => ({ matches: calm }), ResizeObserver: class { observe() {} }, requestAnimationFrame: f => frames.push(f), getComputedStyle: () => ({ color: "lit", getPropertyValue: () => "hole" }) });
    const context = { clearRect() { state.drawn = {}; state.places = []; }, beginPath() { this.n = 0; }, moveTo() {}, ellipse(x, y) { this.n++; if (this.fillStyle === "lit") state.places.push([x, y]); }, fill() { state.drawn[this.fillStyle] = this.n; } };
    const canvas = { style: {}, clientWidth: 105, getContext: () => context }, button = { addEventListener: (_, f) => { state.press = f; } };
    return { state, canvas, button, clock: v => { state.clock = v; }, frame: ms => frames.splice(0).forEach(f => f(ms)), waiting: () => frames.length };
}
const at = Array.from({ length: 25 }, (_, i) => (i + 1) / 25);

test("each grain falls at its moment, and then nothing moves", () => {
    const s = stage();
    pour([{ canvas: s.canvas, at, room: 40, across: 10 }], 2, s.clock, s.button);
    s.frame(5000);
    assert.deepEqual([s.state.drawn, s.state.clock], [{ hole: 40, lit: 0 }, 0]);
    s.frame(6000);
    assert.deepEqual([s.state.drawn, s.state.clock], [{ hole: 40, lit: 12 }, .5], "half of the time, and 12 of 25");
    s.frame(9000);
    assert.deepEqual([s.state.drawn, s.state.clock, s.waiting()], [{ hole: 40, lit: 25 }, 1, 0]);
    // Every grain has a place of its own, and the tray fills from the bottom.
    const { places } = s.state, rows = [...new Set(places.map(p => p[1]))];
    assert.equal(new Set(places.map(String)).size, 25);
    assert.deepEqual(rows.map(y => places.filter(p => p[1] === y).length), [10, 10, 5]);
    assert.deepEqual(rows, rows.toSorted((a, b) => b - a));
    assert(places.every(([x, y]) => x > 0 && x < 105 && y > 0 && y < s.canvas.height));
    s.state.press(), s.frame(20_000);
    assert.equal(s.state.drawn.lit, 0, "once more from the start");
});

test("without motion, all grains are there at once", () => {
    const s = stage({ calm: true });
    pour([{ canvas: s.canvas, at, room: 25, across: 10 }], 2, s.clock, s.button);
    assert.deepEqual([s.state.drawn, s.state.clock, s.waiting()], [{ hole: 25, lit: 25 }, 1, 0]);
});
