// The address /_image of Astro in Node.js
import { imageConfig } from "astro:assets";
import { baseService } from "astro/assets";
import { GET as astro } from "astro/assets/endpoint/node";
import { answers } from "kotsubu/astro/convert";
import { options, stays } from "./shared.mjs";
import { untouched } from "./untouched.mjs";

export const prerender = false;

const { keep } = imageConfig.service?.config ?? {}, images = answers(keep);

export async function GET(context) {
    const { request, logger } = context, url = new URL(request.url), asked = baseService.parseURL(url, imageConfig);
    // Astro knows where its files are, and which others are allowed.
    url.searchParams.set("untouched", untouched.word ??= crypto.randomUUID());
    const source = () => astro({ request: new Request(url, { headers: request.headers }), logger });
    if (!asked?.src || stays(asked.format, asked.src)) return source();
    return images(request, { ...options(asked, imageConfig.service?.config), open: source, key: asked.src });
}
