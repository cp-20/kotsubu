const origin = ORIGIN => name => new URL(name, ORIGIN).href;
/** Servers with the provider of a platform. `count` says what it has done. */
export function app({ ORIGIN, Kotsubu, provider }) {
    const at = origin(ORIGIN), count = { heavy: 0, late: 0, order: [] }, own = Object.create(provider, { run: { async value(job) {
        if (job.task !== "convert") return await provider.run(job);
        if (job.hurry) { count.heavy++; const made = await provider.run(job); count.order.push("first"); return made; }
        count.late++;
        try { return await provider.run(job); } finally { count.late--; count.order.push("second"); }
    } } });
    let tries = 0;
    const here = new Kotsubu(), servers = {
        usual: new Kotsubu(own), here,
        broken: new Kotsubu({ run: () => (count.heavy++, Promise.reject(new Error("no"))) }),
        // Each first try fails, as it can if the other computer has just stopped.
        flaky: new Kotsubu({ run: job => tries++ % 2 ? here.run(job) : Promise.reject(new Error("no")) }),
    };
    return async request => {
        const url = new URL(request.url), [, server, name] = url.pathname.split("/");
        if (server === "log") return Response.json(count);
        const { own, ...options } = JSON.parse(url.searchParams.get("options") ?? "{}");
        try { return await servers[server].fetch(request, { source: own ? () => own === "none" ? null : fetch(at(name)) : at(name), ...options }); } catch (error) { return new Response(error.code ?? String(error.stack), { status: 500 }); }
    };
}
