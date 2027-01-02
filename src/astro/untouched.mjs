/**
 * The endpoint for Node.js gets its files from that of Astro, which would convert them. This word in the address says that it shouldn't, and no visitor knows it.
 * Only that endpoint sets it. The service and the endpoint can be in different bundles, so it has a place that both know.
 */
export const untouched = globalThis[Symbol.for("kotsubu.astro.untouched")] ??= {};
