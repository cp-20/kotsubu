// A large GIF file becomes an animation while it comes: each frame that is there is converted at once. When the last bytes come, only the last
// frames are left to do. The result has the same bytes as if everything had been there from the start. What only the whole file tells is a guess until
// then, see GifArrival in gif.c, and a wrong one makes the work begin again.
import { MAX_INPUT_BYTES } from "../errors.mjs";
import { arrival } from "./arriving.mjs";
import { join } from "./core.mjs";
import { LARGE } from "./input.mjs";
import { boundsOf, qualityOf, room } from "./options.mjs";
import { fewPixels, movieWays, staysWebp } from "./pick.mjs";
import { movieWriter } from "./sequence.mjs";

const ids = { webp: 0, png: 1, avif: 5 };
// The same as MOST_FRAMES in geometry.h. Files with more of them are refused.
const mostFrames = 2000;
// Before so much of the file is there, nobody guesses which format it will be.
const START = 1 / 4;

// The options for an animation
const moving = p => p.moving ?? p;

/** See steps.mjs. */
export const gif = arrival({
    least: LARGE,
    fits: p => p.frame === undefined && moving(p).format in ids,
    needs: p => moving(p).format === "avif" ? ["core", "avif"] : ["core"],
    // The module has the whole file, and a canvas of the same size as in the file.
    alone: true,
    start: ({ core, avif }, p, { size }) => arrivingGif(core, avif, moving(p), size),
});

// `v` and `av` are instances of the common module and the one for AVIF. `size` is how long the file is, if somebody has said it.
function arrivingGif(v, av, p, size) {
    const numbers = q => [qualityOf(q), ids[q.format] | q.ways];
    // The place for what the module says about a file or a frame
    const meta = v._malloc(64), handle = meta && v._gif_arrives(...boundsOf(p), ...numbers(p));
    // `now` are the options of this attempt, and `seen` is what gif_arrived() has said.
    let now = p, seen, used = 0, ended = false;
    // For an AVIF file: who reads the frames, how many there were until now, the writer, and whether one of them can't be in such a file
    let source, done = 0, writer, ways, refused = false;

    // Whether this should be a WebP file, if the file has so many times as many frames as until now. That also depends on its size.
    const stays = (times = 1) => p.instead?.format === "webp" &&
        staysWebp("gif", ended ? used : Math.max(used, size), room(p.ways), ...[seen.width * seen.height * seen.frames, seen.frames, seen.before, seen.after].map(n => n * times));

    // How much of the file is there, as far as somebody knows
    const part = () => ended || !size ? 1 : Math.min(1, used / size);

    // The options that are right if the rest of the file is like the part that is there, or nothing if that isn't sure enough yet
    function guess() {
        if (!p.instead || ended) return stays() ? p.instead : p;
        // With so few pixels, more frames would change the answer.
        if (seen.width * seen.height * seen.frames <= fewPixels) return;
        const time = room(p.ways);
        if (time === Infinity) return p;
        // Nobody knows how much comes. If the frames came faster than they are converted, a wrong guess would take three times as long as to wait. And only with the usual time,
        // more bytes than one MiB don't change the answer by themselves.
        if (!size) return time === 1 && stays() ? p.instead : undefined;
        if (stays()) return p.instead;
        // The less of the file is there, the farther away from the limit its frames have to be.
        const share = part(), far = edge => stays(1 / share / edge);
        return share < START ? undefined : far(2 - share) ? p.instead : far(share) ? undefined : p;
    }

    function begin(options) {
        if (writer) av._moving_free();
        writer = undefined;
        done = 0;
        now = options;
        v._gif_turns(handle, ...numbers(now));
        return go(0);
    }

    // So many more bytes are behind the others. Returns false if only the whole file can tell what comes out.
    function go(length) {
        source = v._gif_arrived(handle, length, meta);
        const [status, frames, before, after, complete, plays, originalWidth, originalHeight, width, height] = v.HEAPU32.subarray(meta >>> 2, (meta >>> 2) + 10);
        seen = { frames, before, after, complete, plays, originalWidth, originalHeight, width, height };
        return !status && (now.format !== "avif" || frames < 2 || draw());
    }

    // Write the frames that are there to an AVIF file.
    function draw() {
        if (!writer) {
            const right = guess();
            if (!right) return true;
            if (right !== p) return begin(right);
        }
        else if (stays()) return begin(p.instead);
        const { frames, before, after, originalWidth, originalHeight, width, height } = seen, sure = movieWays(p.ways, before, after);
        // The effort "small" has a limit, too. Once that is reached, or at the end, it's sure which way is right.
        if (writer && ways !== sure && (ended || ways === p.ways)) return begin(p);
        if (!writer) {
            const share = part(), far = share * (2 - share);
            if (share < START && movieWays(p.ways, Infinity, 0) !== p.ways) return true;
            ways = movieWays(p.ways, before / far, after / far);
            writer = movieWriter(v, av, { ...p, ways, refuses: undefined }, { frames: mostFrames, loops: 0, sums: [before, after] });
        }
        for (; done < frames; done++) {
            const at = v._gif_next(source, done, meta), [ms, ...rows] = v.HEAPU32.subarray(meta >>> 2, (meta >>> 2) + 3);
            const status = at ? writer.add({ ms, rows, sides: [width, height, originalWidth, originalHeight], parts: [[at, width * height * 4]] }) : ms;
            if (!status) continue;
            // It has transparent pixels, or it is too large.
            if (status !== 413 || !at || !p.instead || av._exhausted()) return false;
            refused = true;
            return begin(p.instead);
        }
        return true;
    }

    // The result, or nothing if the usual way has to begin with the whole file
    function finish() {
        const { frames, complete, plays, originalWidth, originalHeight, width, height } = seen;
        // Now it's sure which format is right.
        if (frames < 2 || !complete || (p.instead && !refused && (now !== p) !== stays())) return;
        if (now.format === "avif") {
            av._moving_plays(plays);
            const result = writer.finish();
            return result.status ? undefined : result;
        }
        const at = v._gif_finish(handle) >>> 2;
        return at ? { data: join(v, at), kind: now.format, width, height, originalWidth, originalHeight, frames: v.HEAPU32[at + 3], path: "fast" } : undefined;
    }

    function free() {
        if (writer) av._moving_free();
        writer = undefined;
        if (handle) v._gif_arrival_free(handle);
        v._free(meta);
    }
    if (!handle) return free();
    // All of it gets its place at once if that is sure.
    if (size > 0 && size <= MAX_INPUT_BYTES) v._gif_room(handle, size);
    return {
        take(bytes, last) {
            const to = v._gif_room(handle, bytes.length);
            if (to) v.HEAPU8.set(bytes, to);
            used += bytes.length;
            ended = last;
            const goes = to && go(bytes.length), result = goes && last && finish();
            if (result || (goes && !last)) return result || undefined;
            const end = v._gif_room(handle, 0), again = v.HEAPU8.slice(end - used + (to ? 0 : bytes.length), end);
            if (to) return { again };
            const all = new Uint8Array(used);
            all.set(again);
            all.set(bytes, again.length);
            return { again: all };
        },
        end: free,
    };
}
