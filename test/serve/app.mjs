import { memory, serve } from "./dist/serve.mjs";

const origin = ORIGIN => name => new URL(name, ORIGIN).href;
export function app({ ORIGIN, convert, heavy, cache, after }) {
    const at = origin(ORIGIN), count = { heavy: 0, light: 0, late: 0, order: [] };
    let tries = 0;
    const counted = heavy && (async job => {
        count.heavy++;
        const made = await heavy(job), { improve } = made;
        count.order.push("first");
        return improve ? { ...made, improve: async () => { count.late++; try { return await improve(); } finally { count.late--; count.order.push("second"); } } } : made;
    }), here = convert && ((...all) => (count.light++, convert(...all)));
    if (heavy) counted.most = heavy.most;
    const servers = {
        usual: serve({ heavy: counted, cache, after }), both: serve({ convert: here, heavy: counted, after }), here: serve({ convert: here }), limited: serve({ convert: here, maxBytes: 100_000 }), memory: serve({ convert: here, cache: memory() }),
        whole: serve({ convert: here, maxBytes: 1, strip: false }),
        broken: serve({ heavy: () => (count.heavy++, Promise.reject(new Error("no"))) }),
        // Each first try fails, as it can if the other computer has just stopped.
        flaky: serve({ heavy: job => tries++ % 2 ? convert(job.body, job.options) : Promise.reject(new Error("no")) }),
    };
    return async request => {
        const url = new URL(request.url), [, server, name] = url.pathname.split("/");
        if (server === "log") return Response.json(count);
        const { own, ...options } = JSON.parse(url.searchParams.get("options") ?? "{}");
        try { return await servers[server](request, { source: own ? () => own === "none" ? null : fetch(at(name)) : at(name), ...options }); } catch (error) { return new Response(error.code ?? String(error.stack), { status: 500 }); }
    };
}
