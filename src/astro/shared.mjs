// What the service and the endpoints for Astro have in common

import { usual } from "../engine/patience.mjs";

/** If this process is building a website now. Then there is time for the smallest files. */
export const build = globalThis[Symbol.for("kotsubu.astro.build")] ??= { now: false };

export const objects = "Pictures of pages on demand are converted in this Worker, because it has no Durable Object for them. On the free plan of Cloudflare, a Worker has 10 ms of CPU time, and most pictures need more. Then visitors get an error instead. How to add the object: https://github.com/cp-20/kotsubu/blob/main/docs/astro.md#pages-on-demand";

const places = { __proto__: null, left: 0, center: .5, centre: .5, right: 1, top: 0, bottom: 1 }, across = /^(?:left|right)$/, down = /^(?:top|bottom)$/;
const compass = { __proto__: null, north: "top", northeast: "right top", east: "right", southeast: "right bottom", south: "bottom", southwest: "left bottom", west: "left", northwest: "left top" };
const place = word => /^\d+(?:\.\d+)?%$/.test(word) && parseFloat(word) <= 100 ? parseFloat(word) / 100 : places[word];

/** `object-position` of CSS with keywords and percentages, or a direction of sharp. Everything else is undefined. */
export function position(text) {
    const words = (compass[text.trim().toLowerCase()] ?? text.trim().toLowerCase()).split(/\s+/);
    if (words.length === 1) words.splice(down.test(words[0]) ? 0 : 1, 0, "center");
    else if (down.test(words[0]) || across.test(words[1])) words.reverse();
    const [x, y] = words.map(place);
    if (words.length === 2 && x !== undefined && y !== undefined && !down.test(words[0]) && !across.test(words[1])) return { x, y };
}

const qualities = { __proto__: null, low: 25, mid: 50, high: 80, max: 100 };

/** What Astro says about a picture, as options of convert() */
export function options({ width, height, format, quality, fit, position: where }, { quality: usual, effort, colors } = {}) {
    quality = qualities[quality] ?? (Number(quality) || usual);
    // Without `fit`, sharp cuts, too.
    const cut = width && height && (!fit || fit === "cover"), at = cut && where ? position(where) : undefined;
    return {
        ...width && { width }, ...height && { height }, ...cut && { fit: "cover" }, ...at && { position: at },
        ...format && { format: format === "jpg" ? "jpeg" : format }, ...quality && { quality }, ...effort && { effort }, ...colors && { colors },
    };
}

/** Astro always names both sides, so only `fit` and `position` say whether the shape is another one than that of the original. */
export const patience = ({ fit, position }, { patience: own } = {}) => own !== "auto" ? own : fit || position ? Infinity : usual;

/** Why a picture would look different from what somebody has asked for */
export function* different({ width, height, fit, position: where, background }) {
    if (width && height && fit === "fill") yield 'fit="fill" doesn\'t stretch the picture. It keeps its shape, and is at most as large.';
    else if (width && height && fit === "outside") yield 'fit="outside" works as "inside": the picture is at most as large.';
    else if (fit && !["cover", "contain", "inside", "scale-down", "fill", "outside", "none"].includes(fit)) yield `fit="${fit}" is unknown, and works as "inside".`;
    if (where && width && height && (!fit || fit === "cover") && !position(where)) yield `position="${where}" is unknown, so the middle stays. Keywords and percentages work, such as "top" or "50% 30%".`;
    if (background) yield `background="${background}" does nothing: transparent pictures stay transparent, and have white behind them as JPEG.`;
}

const said = new Set;
/** The same sentence only once */
export function warn(logger, text) {
    if (said.size > 1000 || said.has(text)) return;
    said.add(text);
    if (logger?.warn) logger.warn(text); else console.warn("[kotsubu] " + text);
}

/** The name of a format, from that of a file */
export const ending = source => /\.(\w+)(?:[?#]|$)/.exec(source)?.[1].toLowerCase() ?? "";

/** If a file stays as it is: a drawing that isn't asked for as pixels, or a GIF file, which nobody can write here */
export const stays = (format, source) => format === "svg" || format === "gif" && ending(source) === "gif";
