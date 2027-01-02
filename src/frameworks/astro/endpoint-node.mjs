// The address /_image of Astro in Node.js
import { imageConfig } from "astro:assets";
import { baseService } from "astro/assets";
import { GET as astro } from "astro/assets/endpoint/node";
import { folder, threads } from "kotsubu/nodejs";
import { memory, serve } from "kotsubu/serve";
import { options, patience, stays } from "./shared.mjs";
import { untouched } from "./untouched.mjs";

export const prerender = false;

const { store } = imageConfig.service?.config ?? {}, images = serve({ heavy: threads(), cache: memory(), ...typeof store === "string" && { store: folder(store) } });

export async function GET(context) {
    const { request, logger } = context, url = new URL(request.url), asked = baseService.parseURL(url, imageConfig);
    // Astro knows where its files are, and which others are allowed.
    url.searchParams.set("untouched", untouched.word ??= crypto.randomUUID());
    const source = () => astro({ request: new Request(url, { headers: request.headers }), logger });
    if (!asked?.src || stays(asked.format, asked.src)) return source();
    return images(request, { ...options(asked, imageConfig.service?.config), patience: patience(asked, imageConfig.service?.config), source, key: asked.src });
}
