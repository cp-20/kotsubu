// The first page: Kotsubu in a Worker, next to one other package. Everything is calculated here, when the page is made.
// app.mjs lets the grains fall, and has the list of all pictures.
import { and, change, cons, factor, hero, html, measure, more, named, next, page, part, points, race, section, table, typical, whole } from "./parts.mjs";
import { facts, formats, line, median, ms, percent, rows, share, size, timed, times } from "./stats.mjs";

const LIMIT = 10, WORKER = 128e6, both = list => list.filter(p => p.ours && p.theirs);
/** "a quarter of the memory" says more than a number. */
const fraction = v => [[.25, "a quarter"], [1 / 3, "a third"], [.5, "half"], [2 / 3, "two thirds"]].find(([x]) => Math.abs(v - x) < .03)?.[1] ?? percent(v);

/** The title of the first page, which the second one has, too */
export function headline(data) {
    const all = timed(data), { faster } = facts(all), { bytes } = alike(all);
    return faster > 1.05 ? `${times(faster)} times as fast${bytes < .95 ? `, and ${percent(1 - bytes)} smaller at the same look` : ""}` : "Two packages for small pictures";
}

/** Files that look equally good: our WebP file without a quality as a part of the one of the other package, the points of ours, how many
    have at least 71, and how large the other one's files are without a number. An animation has no points, so both have quality 80 there:
    ours without a quality would only be smaller because it looks a little worse. */
export function alike(list) {
    const some = list.filter(p => p.auto), points = some.map(p => p.auto.usual[1]), films = both(list).filter(p => p.frames > 1);
    return {
        count: some.length, bytes: median([...some.map(p => p.auto.o[0] === null ? NaN : p.auto.usual[0] / p.auto.o[0]), ...films.map(p => (p.s360.k80 ?? [p.ours[1]])[0] / p.theirs[1])]), points: median(points), good: points.filter(v => v >= 71).length, least: Math.min(...points),
        quality: median(some.map(p => p.auto.o[2] ?? NaN)), without: median(some.map(p => p.auto.o[3] / p.auto.usual[0])),
    };
}

const show = v => String(Math.round(v)), seen = list => both(list).filter(p => Number.isFinite(p.ours[2]) && Number.isFinite(p.theirs[2])), ratio = i => list => typical(both(list), p => p.ours[i] / p.theirs[i]), score = who => list => typical(seen(list), p => p[who][2]);
/** What to remember: the numbers of all pictures, and how much better each format gets */
export function summary(data) {
    const all = timed(data), usual = facts(all), memory = ["ours", "theirs"].map(who => typical(both(all), p => p[who][3]));
    const gains = [{ id: "", name: "All pictures", list: all }, ...formats.map(x => ({ ...x, list: all.filter(p => p.format === x.id) }))].filter(x => both(x.list).length)
        .map(x => ({ name: x.name, speed: factor(typical(both(x.list), p => p.o / p.k)), memory: part(ratio(3)(x.list) - 1), files: part(alike(x.list).bytes - 1) }));
    const auto = automatic(all, data.cloud.factor);
    return { usual, memory, gains, numbers: [["speed", "Speed", ms(usual.time.k), `instead of ${ms(usual.time.o)}`], ["memory", "Memory", size(memory[0]), `instead of ${size(memory[1])}`], ["files", "File size", change(alike(all).bytes - 1).replace(/\.\d/, ""), "at the same look"], ...auto ? [["files", "With AVIF", change(auto.bytes[0] - 1).replace(/\.\d/, ""), "with the option accept"]] : []] };
}

/** Our files with `accept`: how many bytes they and the AVIF files of the other package take as a part of its WebP files, all with the same look, how much
    the usual AVIF file of the other one differs from ours, the usual time of both, how many of the pictures are done within 10 ms, and for how many
    we picked AVIF. Without such results, nothing. */
export function automatic(all, factor) {
    const some = all.filter(p => p.auto), part = of => median(some.map(p => p.auto.o[0] === null ? NaN : of(p.auto)));
    if (!some.length) return;
    const within = of => all.filter(p => of(p.s360)?.[0] * factor <= 10).length / all.length;
    return {
        count: some.length, bytes: [part(a => a.k[0] / a.o[0]), 1, part(a => a.o[1] === null ? NaN : a.o[1] / a.o[0])],
        avifs: median(some.map(p => p.auto.o[1] === null ? NaN : p.auto.o[1] / p.auto.k[0])) - 1, time: ["auto", "avif"].map(way => median(some.filter(p => p.s360.auto && p.s360.avif).map(p => p.s360[way][0] * factor))), within: [within(s => s.auto), within(s => s.o), within(s => s.avif)],
        picked: some.filter(p => p.auto.k[2] === "avif").length / some.length,
    };
}

/** How many pictures are done after each time: a curve for each package, and the limit of the free plan */
function curve(all, other) {
    const LAST = 100, at = (who, limit) => share(all, who, limit), y = v => (100 - 100 * v).toFixed(2), path = who => Array.from({ length: LAST + 1 }, (_, x) => `${x} ${y(at(who, x))}`).join("L");
    const mark = limit => ["k", "o"].map(who => `<u class="${who}" style="--y:${at(who, limit).toFixed(4)}"></u>${who === "k" ? limit === 50 ? "" : `<em style="--y:${at(who, limit).toFixed(4)}">${percent(at(who, limit))}</em>` : limit === LAST ? `<em class="o" style="--y:${at(who, limit).toFixed(4)}">${percent(at(who, limit))}</em>` : ""}`).join("");
    return `<div class="curve"><div class="free"></div><div class="all"><span>All ${whole(all.length)} pictures</span></div><svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true"><path class="area" d="M${path("k")}L${path("o").split("L").reverse().join("L")}Z"/><path class="o" d="M${path("o")}"/><path class="k" d="M${path("k")}"/></svg><div class="name" style="left:54%;bottom:calc(${(100 * at("k", 54)).toFixed(1)}% - 32px)">Kotsubu</div><div class="name o" style="right:0;bottom:calc(${(50 * at("o", 60)).toFixed(1)}% - 12px)">${html(other)}</div>${[10, 20, 50, 100].map(limit => `<div class="limit${limit === LIMIT ? " main" : limit === LAST ? " last" : ""}" style="left:${limit}%"><span>${limit}${limit === LAST ? " ms" : ""}</span>${mark(limit)}</div>`).join("")}</div>`;
}
/** The share within 10 ms for each format and number of pixels */
function sizes(all) {
    const steps = [[0, .3, "to 0.3"], [.3, 1, "to 1"], [1, 3, "to 3"], [3, 10, "to 10"], [10, Infinity, "more"]], pixels = p => p.w * p.h * (p.frames ?? 1) / 1e6;
    return table(["Format", ["Megapixels, with all frames", steps.map(s => s[2])]], formats.map(f => [f.name, ...steps.map(([low, high]) => { const some = all.filter(p => p.format === f.id && pixels(p) > low && pixels(p) <= high); return some.length < 4 ? "" : percent(share(some, "k", LIMIT)); })]));
}

/** How large a Worker is, from bundle.mjs. The first row is what most Workers need. */
export function bundles({ rows, other }) {
    const [usual] = rows, gain = v => part(v / other.gzip - 1), n = other.gzip / usual.gzip;
    return { usual, other, number: ["bundle", "Bundle size", size(usual.gzip), `instead of ${size(other.gzip)}`], claim: n > 1.5 ? `${times(n)} times smaller` : `${size(usual.gzip)} instead of ${size(other.gzip)}`, rows: rows.map(r => ({ name: r.about, note: r.name, values: [r.gzip, other.gzip], gain: gain(r.gzip) })) };
}

export function first(data, { style, script, second, bundle } = {}) {
    const all = timed(data), large = timed(data, "s1000"), other = data.other.name, { usual, memory, numbers: four } = summary(data), wide = facts(large), programs = ["Kotsubu", other], f = data.cloud.factor, start = data.start;
    const own = formats.map(x => ({ ...x, all: all.filter(p => p.format === x.id) })).map(x => ({ ...x, list: both(x.all) })).filter(x => x.list.length);
    const row = (of, gain) => own.map(x => ({ name: x.name, note: x.note, values: ["ours", "theirs"].map((who, i) => typical(x.list, p => of(p, who, i))), gain: gain(x.list) }));
    const most = ["ours", "theirs"].map(who => Math.max(...both(all).map(p => p[who][3]))), above = ["ours", "theirs"].map(who => both(all).filter(p => p[who][3] > WORKER).length);
    const mine = who => all.filter(p => !p[who]).length;
    const speed = measure({
        id: "speed", name: "Speed", claim: usual.faster > 1.05 ? `${times(usual.faster)} times as fast` : `${ms(usual.time.k)} instead of ${ms(usual.time.o)}`, programs, show: ms, all: [usual.time.k, usual.time.o],
        text: [`CPU time for the usual picture, as we estimate it for Cloudflare. A larger result, with at most 1000 × 1000 pixels, takes ${ms(wide.time.k)} instead of ${ms(wide.time.o)}.`],
        rows: row((p, _, i) => i ? p.o : p.k, list => factor(typical(list, p => p.o / p.k))), foot: "Bars are medians. The factor compares each picture with itself first.",
    });
    const space = measure({
        id: "memory", name: "Memory", claim: usual.less > .05 ? `${fraction(1 - usual.less)[0].toUpperCase()}${fraction(1 - usual.less).slice(1)} of it` : usual.less < -.05 ? `${percent(-usual.less)} more` : "About as much", programs, show: size, all: memory,
        text: [`WebAssembly memory for the usual picture. A Worker has 128 MB: ${above[0] ? `${whole(above[0])} pictures need more` : "no picture needs more"} with Kotsubu, and ${above[1] ? whole(above[1]) : "none"} with ${html(other)}.`, `The most for a picture is ${size(most[0])}, and ${size(most[1])} with ${html(other)}.`],
        rows: row((p, who) => p[who][3], list => part(ratio(3)(list) - 1)),
    });
    const heads = ["Source, reduced with care", ...programs].map(name => `<div class="head">${html(name)}</div>`).join(""), looks = (data.pairs ?? []).map(p => {
        const img = (name, src) => `<img src="${src}" alt="Part of the picture: ${html(name)}" width="160" height="120" loading="lazy">`;
        return `<div class="about"><b>${html(rows.find(r => r.kinds.includes(p.kind))?.name ?? p.kind)}</b> · <a href="${html(p.page)}" rel="noopener">${html(p.title)}</a> by ${html(p.author)}, ${html(p.license)}</div><figure>${img("Source", p.source)}</figure>${["k", "o"].map((who, i) => `<figure>${img(programs[i], p[who])}<figcaption><b>${(p.bytes[i] / 1000).toFixed(1)} KB</b>${Math.round(p.scores[i])} points</figcaption></figure>`).join("")}`;
    }), pairs = list => `<div class="pairs">${heads}${list.join("")}</div>`;
    // Only one of them is open, so that the next part comes soon.
    const seenAs = looks.length ? `<h3>Two files that look equally good</h3>${pairs(looks.slice(0, 1))}<p class="note">Not our best picture, but the usual one: it has the middle difference between both sizes in its kind.</p>${looks.length > 1 ? more(`More of them: ${data.pairs.slice(1).map(p => named(rows.find(r => r.kinds.includes(p.kind))?.name ?? p.kind)).join(", ")}`, pairs(looks.slice(1))) : ""}` : "";
    // What somebody gets who sets no quality, and with one more option. The files of each comparison look equally good.
    const same = alike(all), auto = automatic(all, f), four4 = [["Kotsubu", "WebP"], ["Kotsubu with accept", "AVIF where that is smaller and the browser shows it"], [other, "WebP"], [other, "AVIF"]].map(([name, note]) => ({ name, note })), ours4 = list => { const a = automatic(list, f); return [alike(list).bytes, a?.bytes[0] ?? NaN, 1, a?.bytes[2] ?? NaN]; };
    const files = measure({
        id: "files", name: "File size", claim: `${percent(Math.abs(1 - same.bytes))} ${same.bytes < 1 ? "smaller" : "larger"} at the same look`, programs: four4, names: ["k", "a", "o", "t"], show: percent, all: ours4(all),
        text: [`Nobody sets a quality for Kotsubu: it looks at each picture and takes what that needs. For ${html(other)}, we looked for the quality at which its files look as good: they have as many points of SSIMULACRA2 as the worse one of ours. Its WebP file is 100%.`,
            auto ? `Outlined bars are with AVIF. Write <code>accept: request.headers.get("Accept")</code>, and Kotsubu picks it where it is smaller: for ${percent(auto.picked)} of these pictures. ${html(other)} has AVIF files that are ${Math.abs(auto.avifs) < .02 ? "about as large" : `${percent(Math.abs(auto.avifs))} ${auto.avifs > 0 ? "larger" : "smaller"}`}, but the usual one takes ${ms(auto.time[1])} instead of ${ms(auto.time[0])}.` : "",
            `Without a number, ${html(other)} takes quality 100. Its files are then without losses, and usually ${times(same.without)} times as large as ours.`],
        // The photos as AVIF files are the same as those in JPEG files, so nobody looked for this quality again.
        rows: own.map(x => ({ name: x.name, note: x.note, values: ours4(x.all), gain: part(alike(x.all).bytes - 1) })).filter(x => x.gain),
        foot: "Bars are medians, and the last column compares both WebP files. Both packages got the same small still pictures, so only the writers count. Animations have no points: there, both have quality 80.",
        inside: `${seenAs}<h3>Is that good enough?</h3><p>100 points are the same picture, and the authors of SSIMULACRA2 call 70 high quality. Our usual file has ${show(same.points)}, ${whole(same.good)} of ${whole(same.count)} have at least 71, and the worst one has ${show(same.least)}. If you want more, <code>quality: 90</code> keeps small details, too, and makes a WebP file about 1.7 times as large.</p>`,
    });
    const worker = bundle && bundles(bundle), upload = worker ? measure({
        id: "bundle", name: "Bundle size", claim: worker.claim, programs, show: size, all: [worker.usual.gzip, worker.other.gzip],
        text: ["What Wrangler uploads, after gzip. The free plan allows 3 MB, for your own code, too.", `A Worker only contains the formats that it imports from Kotsubu. ${html(other)} has one module for all of them.`],
        rows: worker.rows, foot: `Kotsubu ${html(bundle.version)} and ${html(other)} ${html(bundle.other.version)}. The large bars at the top are for the first row.`,
    }) : "";
    const quick = all.filter(p => Math.min(p.k, (p.s360?.fast?.[0] ?? Infinity) * f) <= LIMIT).length / all.length, within = who => share(all, who, LIMIT);
    const free = section(`${percent(within("k"))} of the pictures fit into the free plan`, [`Cloudflare’s free plan has 10 ms of CPU time for a request. With ${html(other)}, ${percent(within("o"))} fit. A paid plan has more, and so does a Durable Object.`, quick > within("k") + .02 ? `With <code>effort: "fast"</code>, ${percent(quick)} fit. Their files are larger.` : "", auto ? `With <code>accept</code>, which also gives AVIF files, ${percent(auto.within[0])} fit.` : ""], curve(all, other), more("How many fit, by format and megapixels", sizes(all)));
    // What isn't good yet, from the numbers
    const camera = all.filter(p => rows.find(r => r.id === "camera").kinds.includes(p.kind)), refused = mine("ours"), animated = all.filter(p => !p.ours && p.frames > 1).length;
    const weak = [
        ...own.map(x => ({ ...x, slow: typical(x.list, p => p.o / p.k) < 1.25, none: !x.all.some(p => p.k <= LIMIT) })).filter(x => x.slow || x.none).map(x => [`${x.name} files ${x.slow ? "are still slow" : "need more than the free 10 ms"}`, `The usual one takes ${ms(typical(x.list, p => p.k))}, and ${ms(typical(x.list, p => p.o))} with ${other}. ${x.none ? "None" : "Few"} of them fit into 10 ms.`]),
        ...camera.length && share(camera, "k", LIMIT) < .5 ? [["Large photos need more than the free 10 ms", `From 8 megapixels, a JPEG photo usually takes ${ms(typical(camera, p => p.k))}, and ${percent(share(camera, "k", LIMIT))} of them fit.`]] : [],
        ...refused ? [["Long animations may be refused", `Kotsubu refuses ${whole(refused)} of the pictures, ${animated > refused / 2 ? "mostly animations with too many pixels" : "because they are too large"}. ${other} refuses ${whole(mine("theirs"))}.`]] : [],
        ...start && start.k > start.o ? [["The Worker takes longer to start", `${ms(start.k * f)} instead of ${ms(start.o * f)}, before its first request. Cloudflare doesn’t count this time as part of the 10 ms.`]] : [],
        ["No crops or filters", "Kotsubu only makes pictures smaller, turns them upright and converts them."],
    ];
    const kinds = [{ ...line({ id: "all", kinds: data.pictures.map(p => p.kind), name: "All pictures" }, all) }, { ...line({ id: "all", kinds: data.pictures.map(p => p.kind), name: "All, at most 1000 pixels" }, large) }, ...rows.map(r => line(r, all)).filter(Boolean)], pair = (v, show) => ["k", "o"].map(i => v && Number.isFinite(v[i]) ? show(v[i]) : "–"), short = ["Kotsubu", "other"];
    const settings = data.table?.length ? table(["Result", "Kind", ["Time", short]], data.table.map(r => [`${r.format === "webp" ? "WebP" : r.format.toUpperCase()}, ${r.width} px`, rows.find(x => x.kinds.includes(r.kind))?.name ?? r.kind, ms(r.k * f), ms(r.o * f)])) : "";
    // The same number means something else in each package, so this is only here.
    const at80 = own.map(x => ({ ...x, list: x.list.filter(p => p.s360.k80) })).filter(x => x.list.length), eighty = at80.length ? table(["Median", ["Points", short], ["Bytes", [...short, "ours"]]], [{ name: "All pictures", list: at80.flatMap(x => x.list) }, ...at80].map(({ name, list }) => { const p = [typical(list, p => p.s360.k80[1]), typical(list, p => p.theirs[2])]; return [name, ...p.map(v => Number.isFinite(v) ? show(v) : "–"), whole(typical(list, p => p.s360.k80[0])), whole(typical(list, p => p.theirs[1])), change(typical(list, p => p.s360.k80[0] / p.theirs[1]) - 1)]; })) : "";
    const numbers = `<section><h2>All numbers</h2>${[
        more("By kind of picture", table(["Median", ["Time", short], ["Memory, the most", short], ["Within 10 ms", short]], kinds.map(l => [l.name, ...pair(l.time, ms), ...pair(l.memory, size), ...pair(l.fits, percent)])), `<p>The other one is ${html(other)}. A picture that a package refuses counts as too slow for it, but in no median.</p>`),
        settings && more("Other sizes and formats of the result", settings),
        more("How this was measured", `<p>Measured on ${html(data.date)} on one core of an ${html(data.cpu.join(" or "))}, the processor of many of Cloudflare’s servers. Both packages took turns on the same machine, with an instance that was warm. We multiply these times by ${f}, because the same conversions took ${data.cloud.low} to ${data.cloud.high} times as long on Cloudflare on ${data.cloud.date}. So all times here are estimates.</p>`,
            `<p>For the times, ${html(other)} got quality 70 for still pictures and 80 for animations. The one with the same look is usually ${show(same.quality)}.</p>`,
            `<p>The first conversion takes ${ms(data.first.k * f)}, and ${ms(data.first.o * f)} with ${html(other)}.</p>`,
            `<p>The quality is that of SSIMULACRA2, compared with a careful reduction of the source. Memory is the WebAssembly memory that a new instance needs for the picture.</p>`),
        `<details id="list"><summary>All pictures, with their times and authors</summary><div class="scroll" id="all"></div></details>`,
        eighty && `<h3>Both packages with quality 80</h3>${eighty}<p class="note">The same number means something else in each package, so look at the points and the bytes together. Much of the difference in points comes from the way to make a picture smaller, not from WebP.</p>`,
    ].filter(Boolean).join("")}</section>`;
    return page({
        title: "Benchmark", about: `Kotsubu next to ${other} in a Cloudflare Worker: speed, memory and file size for ${whole(all.length)} public pictures.`, other: ["compare.html", "On a server"], style,
        top: hero({
            title: headline(data), lead: `Kotsubu makes pictures small in a Cloudflare Worker. Here it is next to <b>${html(other)}</b>, with ${whole(all.length)} public pictures, each as a WebP of at most 360 pixels, and nobody chose a quality for Kotsubu.`,
            jars: [["Kotsubu", 1000 / usual.time.k, `${ms(usual.time.k)} each`], [other, 1000 / usual.time.o, `${ms(usual.time.o)} each`]], clock: "Usual pictures in one second of CPU time, in real time",
            numbers: worker ? [...four, worker.number] : four,
        }),
        body: [speed, space, files, upload, free, cons("What isn’t good yet", [], weak), second ? next("compare.html", "Not in a Worker?", second) : "", numbers],
        footer: `<span>Kotsubu ${html(data.version)}, ${html(data.date)}</span><button type="button" id="csv">Download all numbers (CSV)</button>`,
        script: `<script type="application/json" id="data">${JSON.stringify({ version: data.version, other: data.other, cloud: data.cloud, pictures: data.pictures }).replaceAll("<", "\\u003c")}</script>\n<script type="module">${script}</script>\n`,
    });
}
