// The address /_image of Astro in a Worker
import { imageConfig } from "astro:assets";
import { baseService } from "astro/assets";
import { isRemoteAllowed } from "astro/assets/utils";
import { env } from "cloudflare:workers";
import { cloudflare } from "../../providers/cloudflare/provider.mjs";
import { inside } from "../../serve/kotsubu.mjs";
import { Kotsubu } from "../../worker.mjs";
import { options, stays } from "./shared.mjs";

export const prerender = false;

const { keep } = imageConfig.service?.config ?? {}, images = inside(new Kotsubu(cloudflare({ ...keep !== undefined && { keep } }))).answer;
// A drawing can have scripts, which would run with the rights of this website.
const harmless = { "Content-Security-Policy": "default-src 'none'; style-src 'unsafe-inline'; img-src data:; sandbox", "X-Content-Type-Options": "nosniff" };
const refuse = status => new Response(null, { status });

export async function GET({ request }) {
    const url = new URL(request.url), asked = baseService.parseURL(url, imageConfig);
    if (!asked?.src || !URL.canParse(asked.src, url)) return refuse(400);
    const source = new URL(asked.src, url), own = source.origin === url.origin && !/^[a-z][a-z\d+.-]*:|^[\\/]{2}/i.test(asked.src);
    if (!own && !isRemoteAllowed(source.href, imageConfig)) return refuse(403);
    // Another website could send this Worker to a third one, so nobody follows it.
    const open = () => own ? env.ASSETS.fetch(source) : fetch(source, { redirect: "error" });
    if (stays(asked.format, source.pathname)) {
        const file = await open();
        return file.ok ? new Response(file.body, { headers: { ...Object.fromEntries(file.headers), ...harmless } }) : refuse(file.status);
    }
    return images(request, { ...options(asked, imageConfig.service?.config), open, key: source.href, ...own && { cacheControl: "public, max-age=31536000" } });
}
