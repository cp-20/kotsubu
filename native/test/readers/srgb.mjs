// A test of the decision in profile.c and Spec.Files.saysSrgb. Put the light of
// one sample on either side of each limit, as close as a table can get.
// All comparisons here use integers, including the 2.4 power of the sRGB curve.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import create from "../../../build/readers/srgb.mjs";

const colors = ["r", "g", "b"], samples = Array.from({ length: 256 }, (_, i) => i);
const primaries = [[28578, 14581, 912], [25241, 46981, 6362], [9376, 3972, 46799]];
// The decimal coefficients of the definition, in units of 10^-16.
const unit = 65536n * 10n ** 16n, amounts = [
    ["3.13411215332385", "-1.61739245955187", "-0.49063340456472"],
    ["-0.978787296139183", "1.91627958642662", "0.033454714231382"],
    ["0.0719830443856949", "-0.228985850247545", "1.4053851315845"],
].map(row => row.map(text => {
    const [a, b] = text.split(".");
    return BigInt(a + b.padEnd(16, "0"));
}));

// The sign of n/d minus the given power of the light of v. Up to sample 10 the divisor is 323/25.
// Above it the base is (200v + 11*255)/(211*255). Raise both sides to the fifth power.
function compare(n, d, v, power = 1n) {
    return v <= 10 ? n * (255n * 323n) ** power - d * (BigInt(v) * 25n) ** power :
        n ** 5n * (211n * 255n) ** (12n * power) - d ** 5n * BigInt(200 * v + 11 * 255) ** (12n * power);
}

function first(end, yes) {
    let start = 0;
    while (start < end) {
        const mid = (start + end) >>> 1;
        if (yes(mid)) end = mid;
        else start = mid + 1;
    }
    return start;
}

const scale = 255 * 65535, base = samples.map(v => first(65535, k => compare(BigInt(k), 65535n, v) >= 0));
const gcd = (a, b) => b === 0 ? a : gcd(b, a % b);

// Move one coordinate of each primary by one unit of the profile. Both other
// channels contribute to the chosen limit. The three choices of coordinate
// exercise all nine coefficients. The unmodified primaries also test equality
// at zero and one, where no table entry can be on the far side.
function matrix(channel, lower, offset) {
    const delta = colors.map((_, c) => colors.map((_, i) =>
        offset >= 0 && i === (c + offset) % 3 ? ((amounts[channel][i] < 0n) === lower ? 1 : -1) : 0));
    const changes = amounts.map((row, to) => {
        const extra = delta.map(d => row.reduce((sum, a, i) => sum + a * BigInt(d[i]), 0n));
        const slope = unit + extra[to];
        extra[to] = 0n;
        const min = extra.reduce((s, x) => x < 0n ? s + x : s, 0n), max = extra.reduce((s, x) => x > 0n ? s + x : s, 0n);
        return (v, k, low) => {
            const value = BigInt(k) * slope + BigInt(scale) * (low ? min : max);
            const diff = compare(value, BigInt(scale) * unit, v + (low ? -1 : 1));
            return low ? diff >= 0n : diff <= 0n;
        };
    });
    // At every unchanged sample both inequalities must already hold.
    for (const accepts of changes) for (const v of samples) {
        if (v) assert(accepts(v, base[v] * 255, true));
        if (v < 255) assert(accepts(v, base[v] * 255, false));
    }
    return { xyz: primaries.map((row, c) => row.map((a, i) => a + delta[c][i])), accepts: changes[channel] };
}

// In a table of m+1 entries the weight of the second entry at sample v is
// (v*m mod 255)/255. The possible numerators at this sample are exactly the
// multiples of gcd(v,255). To make k/scale, interpolate between consecutive
// entries with this remainder. At m >= 510 no two samples share an entry.
function curve(v, k) {
    let m = 510;
    while (v * m % 255 !== k % 255) {
        ++m;
        assert(m < 765);
    }
    const values = new Uint16Array(m + 1);
    for (const i of samples) {
        const a = Math.floor(i * m / 255), to = Math.floor((i + 1) * m / 255);
        values.fill(i === v ? Math.floor(k / 255) : base[i], a, to);
        if (i === v && k % 255) ++values[a + 1];
        const part = i * m % 255;
        assert.equal(values[a] * (255 - part) + (part ? values[a + 1] * part : 0), i === v ? k : 255 * base[i]);
    }
    return values;
}

// Forms 3 and 4. An exponent of 77/32 is close to 2.4 and is exact in
// 16.16. With e = 0 it is enough to compare the 32nd powers. Vary the
// intercept b to cross each end of the interval accepted by all samples.
const gamma = 77 * 2048, a = 62119, c = 5072, d = 2651;
function parameters(form, b) {
    const numbers = [gamma, a, b, c, d, ...form === 4 ? [0, 8] : []];
    const bytes = Buffer.alloc(12 + numbers.length * 4);
    bytes.write("para");
    bytes.writeUInt16BE(form, 8);
    numbers.forEach((x, i) => bytes.writeInt32BE(x, 12 + 4 * i));
    return bytes;
}

function holds(form, b, lower) {
    return samples.every(v => {
        if (lower ? v === 0 : v === 255) return true;
        const n = v + (lower ? -1 : 1), den = 255 * 65536;
        const sign = v * 65536 < 255 * d
            ? compare(BigInt(c * v + (form === 4 ? 8 * 255 : 0)), BigInt(den), n)
            : compare(BigInt(Math.min(den, a * v + b * 255)) ** 77n, BigInt(den) ** 77n, n, 32n);
        return lower ? sign >= 0n : sign <= 0n;
    });
}

function table(values) {
    const bytes = Buffer.alloc(12 + 2 * values.length);
    bytes.write("curv");
    bytes.writeUInt32BE(values.length, 8);
    values.forEach((x, i) => bytes.writeUInt16BE(x, 12 + 2 * i));
    return bytes;
}

const standard = table(base);
function profile(xyz, channel, trc) {
    const file = Buffer.alloc(4096);
    file[8] = 4;
    file.write("mntrRGB XYZ ", 12);
    file.write("acsp", 36);
    file.writeUInt32BE(6, 128);
    let at = 132 + 6 * 12;
    const tag = (i, name, size) => {
        const entry = 132 + i * 12, start = at;
        file.write(name, entry);
        file.writeUInt32BE(at, entry + 4);
        file.writeUInt32BE(size, entry + 8);
        at += (size + 3) & ~3;
        return start;
    };
    for (const [c, color] of colors.entries()) {
        const p = tag(c, color + "XYZ", 20);
        file.write("XYZ ", p);
        xyz[c].forEach((x, i) => file.writeInt32BE(x, p + 8 + 4 * i));
        const bytes = c === channel ? trc : standard;
        bytes.copy(file, tag(3 + c, color + "TRC", bytes.length));
    }
    file.writeUInt32BE(at, 0);
    return file.subarray(0, at);
}

const wasm = await create(), block = wasm._malloc(4096);
assert(block);
const show = new URL("../../../build/native/lake/bin/show", import.meta.url).pathname;
const folder = mkdtempSync(join(tmpdir(), "profile-")), cases = [];
let limits = 0, accepted = 0, refused = 0;
function batch() {
    if (!cases.length) return;
    const actual = execFileSync(show, ["--srgb", ...cases.map(c => c.path)], { encoding: "utf8" }).trimEnd().split("\n");
    assert.equal(actual.length, cases.length);
    for (const [i, { title, expected }] of cases.entries()) assert.equal(actual[i], String(expected), "saysSrgb " + title);
    cases.length = 0;
}

function check(file, title, expected) {
    wasm.HEAPU8.set(file, block);
    assert.equal(wasm._profile_is_srgb(block, file.length), expected, "profile_is_srgb " + title);
    const path = join(folder, cases.length + ".icc");
    writeFileSync(path, file);
    cases.push({ title, expected, path });
    if (cases.length === 128) batch();
    if (expected) ++accepted;
    else ++refused;
}

try {
    for (const [channel, color] of colors.entries()) for (const lower of [true, false]) for (const offset of [-1, 0, 1, 2]) {
        const { xyz, accepts } = matrix(channel, lower, offset);
        for (const v of samples.slice(lower ? 1 : 0, lower ? 256 : 255)) {
            const step = gcd(v, 255), last = scale / step;
            const at = first(last + 1, i => accepts(v, step * i, lower) === lower);
            // At the two endpoints with unchanged primaries there is only the side inside the interval.
            if (at === 0 || at > last) assert(offset === -1 && (lower ? v === 1 : v === 254));
            else ++limits;
            for (const i of [at - 1, at]) if (i >= 0 && i <= last) {
                const k = step * i, expected = Number(accepts(v, k, lower));
                assert.equal(!!expected, (i === at) === lower);
                if (lower ? v < 255 : v > 0) assert(accepts(v, k, !lower));
                const file = profile(xyz, channel, table(curve(v, k)));
                const title = [color, v, lower ? "lower" : "upper", "primaries", offset, k + "/" + scale].join(" ");
                check(file, title, expected);
            }
        }
    }
    assert.equal(limits, 3 * 2 * 255 * 4 - 6);
    for (const form of [3, 4]) for (const lower of [true, false]) {
        const at = first(8192, b => holds(form, b, lower) === lower);
        assert(at > 0 && at < 8192);
        for (const [channel, color] of colors.entries()) {
            ++limits;
            for (const b of [at - 1, at]) {
                assert(holds(form, b, !lower));
                const expected = Number(holds(form, b, lower));
                assert.equal(!!expected, (b === at) === lower);
                check(profile(primaries, channel, parameters(form, b)), [color, "form", form, "b", b].join(" "), expected);
            }
        }
    }
    batch();
} finally {
    wasm._free(block);
    rmSync(folder, { recursive: true, force: true });
}
assert.equal(limits, 3 * 2 * 255 * 4 - 6 + 12);
assert.equal(accepted, limits + 6);
assert.equal(refused, limits);
console.log(`C and Lean agree with the exact comparison at ${limits} pairs of adjacent values and 6 endpoints, ${accepted} accepted and ${refused} refused.`);
