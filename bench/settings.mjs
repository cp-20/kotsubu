import assert from "node:assert/strict";
import { resolve } from "node:path";
import { groups, pictures } from "./pictures.mjs";

/** Which pictures of each group a run takes, and where its results are */
export function scope(args = process.argv) {
    const smoke = args.includes("--smoke"), every = Number(args.find(a => a.startsWith("--every="))?.slice(8) ?? 1);
    if (!Number.isSafeInteger(every) || every < 1) throw new Error("--every needs a positive integer");
    const chosen = groups.flatMap(g => pictures.filter(p => p.group === g.id).filter((_, i) => smoke ? i === 0 : i % every === 0));
    return { complete: !smoke && every === 1, chosen, smoke,
        root: resolve("bench/local", (args.includes("--more") ? "more-" : "") + (smoke ? "smoke" : every > 1 ? "every" + every : "run")) };
}

// What the pictures become. The first one is for all of them and for all engines, the others show
// what changes with the size, the quality and the format, for every eighth picture.
const setting = (format, quality, width, more = { every: 8 }) => ({ id: `${format}-${quality}-${width}`, format, quality, width, ...more });

export const settings = [
    setting("webp", 80, 360, { every: 1, compare: true }),
    ...[128, 720, 1280].map(width => setting("webp", 80, width)),
    ...[128, 360, 720, 1280].flatMap(width => [["webp", 95], ["webp", 100], ["jpeg", 80], ["png", 100], ["avif", 60]].map(([format, quality]) => setting(format, quality, width))),
];

// The full comparison includes pictures that a package can refuse. The smoke
// test chooses one of each kind that Kotsubu must convert in workerd.
export function mainResults({ rows, engines }, id, smoke) {
    const measured = rows.filter(r => r.id === id && r.setting === settings[0].id);
    assert.deepEqual(measured.map(r => r.engine).sort(), Object.keys(engines).sort(), "Missing or repeated measurement for " + id);
    if (smoke) {
        const ours = measured.find(r => r.engine === "kotsubu");
        assert(ours && !("error" in ours), `Kotsubu did not convert ${id}: ${ours?.error ?? "no result"}`);
    }
    return measured;
}
