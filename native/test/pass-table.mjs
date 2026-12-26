// A line such as "    read_runs 2: 4 bytes + 1 pixels + 100" belongs to
// the file above it. The number of the loop distinguishes it from its siblings.
export const units = ["bytes", "pixels", "result", "frames", ""];

export function readTable(text, loops, never) {
    const bounds = new Map();
    let file;
    for (const line of text.trimEnd().split("\n")) {
        if (!line.startsWith(" ")) { file = line; continue; }
        const [, name, sum] = line.match(/^ {4}(.+): (.+)$/) ?? [];
        const loop = file + " " + name, bound = units.map(() => 0);
        if (!name || bounds.has(loop)) throw new Error("Invalid or repeated bound: " + line);
        for (const term of sum.split(" + ")) {
            const [number, unit = "", extra] = term.split(" "), i = units.indexOf(unit);
            if (extra !== undefined || i < 0 || bound[i] || !(+number > 0 && Number.isFinite(+number)))
                throw new Error("Invalid bound: " + line);
            bound[i] = +number;
        }
        bounds.set(loop, bound);
    }
    // Check the entire compiled module before the first conversion. A test
    // that never visits a new loop cannot notice its missing bound by counting.
    const missing = [...loops].filter(name => !bounds.has(name) && !never.has(name)), obsolete = [...bounds.keys()].filter(name => !loops.has(name));
    if (missing.length || obsolete.length)
        throw new Error([missing.length && "No bound for " + missing.join(", "), obsolete.length && "Obsolete bound for " + obsolete.join(", ")].filter(Boolean).join(". "));
    for (const [name, reason] of never) {
        if (!reason.trim()) throw new Error("Unexplained exception for " + name);
        if (!loops.has(name) || bounds.has(name)) throw new Error("Obsolete exception for " + name);
    }
    return bounds;
}
