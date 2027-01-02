// Names of options. Somebody who comes from an older version should read what to write now.
import { KotsubuError } from "../errors.mjs";

const more = " https://github.com/cp-20/kotsubu/blob/main/docs/moving.md";
const provider = "What does the work is a provider now: new Kotsubu(cloudflare()) or new Kotsubu(node()).";
const chosen = "Kotsubu chooses this now.";
const gone = {
    patience: "Nothing takes its place: visitors wait for the picture that they have asked for.",
    cacheControl: "Send the header Cache-Control with the original, for example in the Response of the option source.",
    key: "Each address is one picture. With a header Cookie or Authorization, source runs for each request.",
    cpuMs: 'Use effort: "balanced" or "small", which have as much time as they need.',
    colors: "This now always follows from the format, the quality and the source.",
    maxBytes: "Nothing takes its place.",
    strip: "Visitors never get what a camera has written.",
    heavy: provider, convert: provider, cache: provider, after: provider,
    objects: chosen, each: chosen,
};

/** How many letters somebody has to change, add, leave out or swap */
function apart(a, b) {
    const rows = [Array.from({ length: b.length + 1 }, (_, j) => j)];
    for (let i = 1; i <= a.length; i++) {
        rows.push([i]);
        for (let j = 1; j <= b.length; j++) {
            rows[i][j] = Math.min(rows[i - 1][j] + 1, rows[i][j - 1] + 1, rows[i - 1][j - 1] + (a[i - 1] !== b[j - 1]));
            if (a[i - 1] === b[j - 2] && a[i - 2] === b[j - 1]) rows[i][j] = Math.min(rows[i][j], rows[i - 2][j - 2] + 1);
        }
    }
    return rows[a.length][b.length];
}

/** Everything that has another name than these is an error that says what to do. `others` has sentences for names that are only wrong here. */
export function check(options, names, others = {}) {
    for (const name in options) {
        if (names.includes(name)) continue;
        const near = names.filter(one => apart(name.toLowerCase(), one.toLowerCase()) <= Math.min(2, name.length >> 1));
        throw new KotsubuError("INVALID_OPTIONS", Object.hasOwn(others, name) ? others[name] : Object.hasOwn(gone, name) ? `The option ${name} is gone in 0.21. ${gone[name]}${more}` : `Unknown option: ${name}.${near.length ? ` Did you mean ${near.join(" or ")}?` : ""}`);
    }
}
