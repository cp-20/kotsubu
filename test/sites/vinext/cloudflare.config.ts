import { bindings, defineConfig, exports } from "cf/config";

export default defineConfig({
    worker: {
        name: "my-site",
        compatibilityDate: "2026-12-01",
        compatibilityFlags: ["nodejs_compat"],
        entrypoint: "kotsubu/vinext/worker",
        exports: { Images: exports.durableObject({ storage: "sqlite" }) },
        assets: { htmlHandling: "none", notFoundHandling: "none" },
        env: { ASSETS: bindings.assets() },
    },
});
