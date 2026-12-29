// The programs that native.mjs compares Kotsubu with, and how it calls them. All of them get the options that make the same picture.
import assert from "node:assert/strict";
import { execFile, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { readFile, writeFile } from "node:fs/promises";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";
import sharp from "sharp";

export const run = promisify(execFile);
const local = resolve("bench/local");

/* ---- FFmpeg ---- */

// ffmpeg.org has no programs for Linux itself, and links to these. The last build of a month stays there for two years.
const release = { tag: "autobuild-2026-11-30-12-45", file: "ffmpeg-n9.1-7-gb19b76de55-linux64-gpl-9.1.tar.xz", sha256: "1baa4ab43583a6c9882e7c7e61ed3bf16f8f09254c9a4265d616c30fe1fdf173" };
export const ffmpegSource = `https://github.com/BtbN/FFmpeg-Builds/releases/download/${release.tag}/${release.file}`;
/** FFmpeg 9.1, or the program that the variable FFMPEG names */
export async function ffmpeg() {
    if (process.env.FFMPEG) return process.env.FFMPEG;
    const at = join(local, "ffmpeg-" + release.sha256.slice(0, 8)), program = join(at, "ffmpeg");
    if (existsSync(program)) return program;
    assert(process.platform === "linux" && process.arch === "x64", "Only for Linux on x86-64. Otherwise, set FFMPEG.");
    const response = await fetch(ffmpegSource), data = Buffer.from(await response.arrayBuffer());
    assert(response.ok, `${ffmpegSource}: ${response.status}`);
    assert.equal(createHash("sha256").update(data).digest("hex"), release.sha256, "This is another file now");
    mkdirSync(at, { recursive: true });
    writeFileSync(join(at, "all.tar.xz"), data);
    await run("tar", ["xJf", "all.tar.xz", "--strip-components=2", release.file.replace(".tar.xz", "/bin/ffmpeg")], { cwd: at });
    return program;
}
export const quiet = ["-hide_banner", "-loglevel", "error", "-nostdin", "-y"];

/** The arguments that turn a file into a WebP. `about` is what sharp says about the source, `loop` how often an animation repeats. */
export function ffmpegArguments(from, to, { width, height, quality = 80, about, moves, loop, threads, plain }) {
    const scale = `scale=${width}:${height}:flags=lanczos+accurate_rnd+full_chroma_int`, svg = about.format === "svg";
    // FFmpeg also mixes the colors of transparent pixels into their neighbors, and librsvg's colors are already multiplied with
    // their transparency, which FFmpeg doesn't say. These filters make both right. `plain` leaves them out.
    const filter = !about.hasAlpha || plain ? scale : svg ? `setparams=alpha_mode=premultiplied,${scale},unpremultiply=inplace=1` : `format=rgba,premultiply=inplace=1,${scale},unpremultiply=inplace=1`;
    return [...quiet, ...threads ? ["-threads", threads, "-filter_threads", threads] : [], ...svg ? ["-width", width, "-height", height, "-keep_ar", 0] : [], "-i", from,
        "-vf", filter, "-c:v", moves ? "libwebp_anim" : "libwebp", ...quality ? ["-quality", quality] : [], ...moves ? ["-loop", loop ?? 0] : ["-frames:v", 1], ...threads ? ["-threads", threads] : [], to].map(String);
}

/** Run a program, and get [ms of CPU of all its threads, ms on the clock, largest memory in KB], or an error */
export function timedProcess(command, args, folder) {
    const spent = join(folder, "spent"), note = join(folder, "spent.json");
    if (!existsSync(spent)) assert.equal(spawnSync("cc", ["-O2", "-o", spent, fileURLToPath(new URL("spent.c", import.meta.url))], { stdio: "inherit" }).status, 0, "This needs a compiler for C");
    const r = spawnSync(spent, [note, command, ...args.map(String)], { encoding: "utf8", timeout: 120_000, killSignal: "SIGKILL" });
    if (r.error || r.status) return { error: r.error?.code === "ETIMEDOUT" ? "TIMEOUT" : (r.stderr.trim().split("\n").at(-1) || "exit " + r.status).slice(0, 160) };
    return { t: JSON.parse(readFileSync(note)) };
}

/* ---- Packages: file in, file out, like a server ---- */

export async function kotsubu(folder = "dist") {
    const { convert, warmUp } = await import(new URL("node.mjs", `file://${resolve(folder)}/`));
    await warmUp();
    return async (from, to, { width, height, format = "webp", quality = 80, ...more }) => {
        const r = await convert(await readFile(from), { width, height, format, ...format !== "png" && { quality }, ...more });
        await writeFile(to, r.data);
        return r;
    };
}
/** sharp draws an SVG file in the size that it names, and enlarges that. With this density, it has the right size at once. */
export const densityFor = (about, side) => about.format === "svg" ? { density: Math.min(1e5, Math.max(1, 72 * side / Math.max(about.width, about.height))) } : {};
export const bySharp = async (from, to, { width, height, quality = 80, about, moves, webp }) =>
    sharp(from, { limitInputPixels: false, animated: moves, ...densityFor(about, Math.max(width, height)) }).autoOrient().resize(width, height, { fit: "fill" }).webp({ quality, ...webp }).toFile(to);
