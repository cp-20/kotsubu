// For code that was written for Cloudflare Images: the methods of its binding
import { binding } from "./frameworks/binding.mjs";
import { cloudflare } from "./providers/cloudflare/provider.mjs";
import { inside } from "./serve/kotsubu.mjs";
import { Kotsubu, metadata } from "./worker.mjs";

/** An object for `env.IMAGES`: `{ ...env, IMAGES: imagesBinding({ request }) }`. With `request`, all visitors of a data center share its objects. */
export function imagesBinding({ request } = {}) {
    const { provider, formats } = inside(new Kotsubu(cloudflare()));
    return binding(job => provider.run({ task: "convert", formats, hurry: true, request, ...job }), metadata);
}
