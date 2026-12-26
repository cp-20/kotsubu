import { resolve } from "node:path";
import { groups, pictures } from "./pictures.mjs";

/** Which pictures of each group a run takes, and where its results are */
export function scope(args = process.argv) {
    const smoke = args.includes("--smoke"), every = Number(args.find(a => a.startsWith("--every="))?.slice(8) ?? 1);
    if (!Number.isSafeInteger(every) || every < 1) throw new Error("--every needs a positive integer");
    const chosen = groups.flatMap(g => pictures.filter(p => p.group === g.id).filter((_, i) => smoke ? i === 0 : i % every === 0));
    return { complete: !smoke && every === 1, chosen, smoke,
        root: resolve("bench/local", smoke ? "smoke" : every > 1 ? "every" + every : "run") };
}

// What the pictures become. The first one is for all of them and for all engines, the others show
// what changes with the size, the quality and the format, for every eighth picture.
const setting = (format, quality, width, more = { every: 8 }) => ({ id: `${format}-${quality}-${width}`, format, quality, width, ...more });

export const settings = [
    setting("webp", 80, 360, { every: 1, compare: true }),
    ...[128, 720, 1280].map(width => setting("webp", 80, width)),
    ...[128, 360, 720, 1280].flatMap(width => [["webp", 95], ["webp", 100], ["jpeg", 80], ["png", 100], ["avif", 60]].map(([format, quality]) => setting(format, quality, width))),
];
