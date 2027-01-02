import { defineConfig, exports } from "cf/config";

export default defineConfig({
    worker: {
        name: "my-site",
        compatibilityDate: "2026-12-01",
        entrypoint: "kotsubu/astro/worker",
        exports: { Images: exports.durableObject({ storage: "sqlite" }) },
    },
});
