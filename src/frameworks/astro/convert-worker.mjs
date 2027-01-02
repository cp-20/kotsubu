// What the service for Astro needs in a Worker. The endpoint makes the pictures there, so this only loads something if somebody else asks.
export const convert = async (...picture) => (await import("../../worker.mjs")).convert(...picture);
