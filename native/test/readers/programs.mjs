// What programs say about image files, to compare them: the definitions in native/proofs/Spec, the built
// package, and ffmpeg
import { execFileSync, spawn } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { convert } from "../../../dist/lite-node.mjs";
import { readPng } from "./sources.mjs";

const show = new URL("../../../build/native/lake/bin/show", import.meta.url).pathname;
const parts = (list, size) => Array.from({ length: Math.ceil(list.length / size) }, (_, i) => list.slice(size * i, size * (i + 1)));

// Give a function the names of files with this content, in a folder which is gone afterwards.
async function named(files, run) {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
    try {
        return await run(files.map((data, i) => {
            const name = join(folder, String(i));
            writeFileSync(name, data);
            return name;
        }));
    } finally {
        rmSync(folder, { recursive: true });
    }
}

// Do this for all members of a list, several at the same time
export async function each(list, run) {
    const results = [], count = Math.min(8, Number(process.env.CPUS) || availableParallelism());
    let next = 0;
    await Promise.all(Array.from({ length: count }, async () => {
        for (let i; (i = next++) < list.length;) results[i] = await run(list[i], i);
    }));
    return results;
}

/* ---- The definitions ---- */

// What the definitions say about each file: a movie, or why there is none (native/proofs/Show.lean)
export async function defined(files) {
    const found = [];
    for (const some of parts(files, 200))
        found.push(...await named(some, names => execFileSync(show, names, { encoding: "utf8", maxBuffer: 1 << 29 }).trim().split("\n").map(line => JSON.parse(line))));
    return found;
}
export const reason = movie => movie.damaged ?? movie.unsupported ?? movie.undefined;

// Exact numbers can be texts like "255/2".
const exact = n => typeof n === "number" ? n : n.split("/").reduce((a, b) => a / b);

// The pixels of a step as red, green, blue and alpha from 0 to 255, where colors are multiplied with alpha
export const light = step => parts(step.pixels.pixels.map(exact), 4);

/* ---- Our package ---- */

// Each file without losses: { w, h, pixels }, or { error } with its code
export const ours = (files, options) => each(files, async file => {
    try {
        return readPng(Buffer.from((await convert(file, { format: "png", ...options })).data))[0];
    } catch (error) {
        if (!error.code) throw error;
        return { error: error.code };
    }
});

// Why our package may refuse a file of an unsupported kind (`Request.Reason` in Contract.lean). If a file is
// damaged, it can give any reason.
export const reasons = ["UNSUPPORTED_FORMAT", "LIMIT_EXCEEDED"];

/* ---- ffmpeg ---- */

// Returns the messages, or null if ffmpeg stops with an error.
const run = (options, input) => new Promise((resolve, reject) => {
    const process = spawn("ffmpeg", ["-v", "error", "-threads", "1", ...options], { stdio: ["pipe", "ignore", "pipe"] });
    let text = "";
    process.stderr.setEncoding("latin1").on("data", more => { text += more; });
    process.stdin.on("error", () => {}).end(input);
    process.on("error", reject).on("close", code => resolve(code ? null : text));
});

// The size and the pixels of an image with the simple header of PAM
function readPam(file) {
    const end = file.indexOf("ENDHDR\n") + 7, header = file.toString("latin1", 0, end);
    const [w, h, depth] = ["WIDTH", "HEIGHT", "DEPTH"].map(name => Number(header.match(`${name} (\\d+)`)?.[1]));
    return end > 6 && file.length === end + w * h * depth ? { w, h, pixels: file.subarray(end) } : null;
}

// The first picture of each file as RGBA, or null for an error. It takes long to start ffmpeg, so it reads
// many files at once. If that fails, it reads each half on its own. With `strict`, every message is an error.
export async function ffmpeg(files, demuxer, strict = false) {
    const read = async some => {
        const found = await named(some, async names => {
            const text = await run([...names.flatMap(name => ["-f", demuxer, "-i", name]),
                ...names.flatMap((name, i) => ["-map", `${i}:v`, "-frames:v", "1", "-c:v", "pam", "-pix_fmt", "rgba", "-f", "image2pipe", `${name}.pam`])]);
            return text === null || strict && text ? null : names.map(name => readPam(readFileSync(`${name}.pam`)));
        });
        const half = some.length >> 1;
        return found ?? (half ? [...await read(some.slice(0, half)), ...await read(some.slice(half))] : [null]);
    };
    return (await each(parts(files, 16), read)).flat();
}

// A file with these pixels (3 bytes for each), from one of the encoders of ffmpeg
export async function encoded({ w, h, rgb }, encoder, layout) {
    return named([rgb], async ([name]) => {
        if (await run(["-f", "rawvideo", "-pix_fmt", "rgb24", "-s", `${w}x${h}`, "-i", name, "-frames:v", "1", "-pix_fmt", layout, "-c:v", encoder, "-f", "image2pipe", `${name}.out`]) === null)
            throw new Error(`ffmpeg can't write ${encoder} with ${layout}`);
        return readFileSync(`${name}.out`);
    });
}

/* ---- Comparisons ---- */

const failures = new Map();
export function check(holds, what, data = Buffer.alloc(0)) {
    if (holds) return;
    const kind = what.slice(0, 70);
    failures.set(kind, (failures.get(kind) ?? 0) + 1);
    if (failures.size < 9 && failures.get(kind) < 4) console.log(`WRONG: ${what} ${data.length < 400 ? data.toString("hex") : `${data.length} bytes`}`);
}
export function finish() {
    for (const [what, n] of failures) console.log(`${n} times wrong: ${what}`);
    if (!failures.size) console.log("everything is right");
    process.exitCode = failures.size ? 1 : 0;
}

// The largest differences between a found picture and the exact light of a definition, for alpha and for colors before
// these are multiplied with it: first where the exact value is a whole number, and then where it isn't. Or null if this
// is something else.
export function distances(found, { w, h, pixels }) {
    if (found?.w !== w || found.h !== h) return null;
    let whole = 0, between = 0;
    pixels.forEach((light, i) => {
        const alpha = light[3];
        for (let j = 0; j < 4; j++) {
            // Nobody sees the color of a transparent pixel.
            if (j < 3 && !found.pixels[4 * i + 3]) continue;
            const value = j < 3 ? light[j] * 255 / (alpha || 1) : alpha, far = Math.abs(found.pixels[4 * i + j] - value);
            if (Math.abs(value - Math.round(value)) < 1e-6) whole = Math.max(whole, far);
            else between = Math.max(between, far);
        }
    });
    return { whole, between };
}

// Are all numbers exact, or one of the two nearest ones if there are bits for more levels? Our package has to choose the
// nearest one, which is at most 1 / 2 away.
export const nearest = 0.5 + 1e-6;
export function right(found, picture, most = 1 - 1e-6) {
    const far = distances(found, picture);
    return !!far && far.whole < 1e-6 && far.between < most;
}

// How many files of each kind there are, and how many of them each program reads
export function table(kinds, readers) {
    const count = new Map();
    for (const kind of kinds) count.set(kind, (count.get(kind) ?? 0) + 1);
    for (const [kind, n] of [...count].sort((a, b) => b[1] - a[1]))
        console.log(`  ${String(n).padStart(4)} ${kind}: ${Object.entries(readers).map(([name, found]) => `${name} ${found.filter((picture, i) => kinds[i] === kind && picture?.w).length}`).join(", ")}`);
}
