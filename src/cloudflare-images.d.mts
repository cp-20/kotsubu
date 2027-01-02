/**
 * For code that was written for the binding of Cloudflare Images: an object with the same methods, `{ ...env, IMAGES: imagesBinding({ request }) }`. It makes pictures
 * in the class `Images` of kotsubu/cloudflare, or in this Worker if there is none. Whatever it can't do is an error with the same `code` as in Cloudflare's, such as draw(), text(), hosted, blur
 * or rotate. Pictures never grow. Without `quality`, each one gets what it needs. With `request`, all visitors of a data center share its objects. Nothing stays in a cache.
 */
export function imagesBinding(options?: { request?: Request }): ImagesBinding;
