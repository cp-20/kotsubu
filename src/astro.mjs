// An integration for Astro
import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { build, objects } from "./frameworks/astro/shared.mjs";
import { wrong } from "./engine/options.mjs";
import { check } from "./serve/known.mjs";

const { version } = JSON.parse(readFileSync(new URL("../package.json", import.meta.url), "utf8"));
const file = name => fileURLToPath(new URL(name, import.meta.url));

/** `quality` and `effort` are those of convert(), for all pictures that don't say something else. With `keep`, results of pages on demand stay. */
export default function kotsubu(options = {}) {
    check(options, ["quality", "effort", "keep"]);
    const problem = wrong(options);
    if (problem) throw new Error(`kotsubu(): ${problem}`);
    // The names of all files depend on these two, so that an older build doesn't count after a change. So there must not be a path of this computer.
    const service = { entrypoint: "kotsubu/astro/service", config: { ...options, version } };
    return {
        name: "kotsubu",
        hooks: {
            "astro:config:setup"({ command, config, updateConfig }) {
                build.now = command === "build";
                const adapter = config.adapter?.name, cloudflare = adapter === "@astrojs/cloudflare";
                updateConfig({
                    image: {
                        // An adapter comes first, and may have set two services. The configuration is merged, so both need to be replaced.
                        service: "runtime" in config.image.service ? { build: service, runtime: service } : service,
                        // The server of Node.js for development finds files that Vite has not built yet, so it stays.
                        ...(cloudflare || adapter === "@astrojs/node" && command !== "dev") && { endpoint: { entrypoint: file(`./frameworks/astro/endpoint-${cloudflare ? "worker" : "node"}.mjs`) } },
                    },
                    vite: {
                        plugins: [{
                            name: "kotsubu",
                            enforce: "pre",
                            // The service has to become a part of the website, because Vite writes something into the modules of Astro. With a whole path, it does. The rest of
                            // this package stays as it is in Node.js, where it looks for WebAssembly next to its files.
                            resolveId: id => id === service.entrypoint ? file("./frameworks/astro/service.mjs") : undefined,
                            // The server for development would pack these modules as JavaScript, and lose their WebAssembly.
                            configEnvironment: () => ({ optimizeDeps: { exclude: ["kotsubu"] } }),
                        }],
                    },
                });
            },
            "astro:config:done"({ config, buildOutput, logger }) {
                if (config.adapter?.name !== "@astrojs/cloudflare" || buildOutput !== "server") return;
                const files = ["cloudflare.config.ts", "cloudflare.config.mts", "cloudflare.config.js", "cloudflare.config.mjs", "wrangler.jsonc", "wrangler.json", "wrangler.toml"].map(name => new URL(name, config.root));
                if (!files.some(file => existsSync(file) && /\bImages\b/.test(readFileSync(file, "utf8")))) logger.warn(objects);
            },
        },
    };
}
