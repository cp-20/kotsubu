# A provider of your own

[Quick start](../README.md) · [Serve pictures](serve.md) · [On Cloudflare](cloudflare.md) · [API](api.md)

A provider tells Kotsubu where the work happens, and where results stay. [`cloudflare()` and `node()`](serve.md) are such providers, and nothing in them is secret: everybody can write one, for example for a queue, for another cloud or for a bucket.

This one lets another server do the work, and keeps the results in a bucket. It's the whole file, and our tests run it:

```js
// elsewhere.mjs
import { Kotsubu } from "kotsubu";

export const elsewhere = (address, bucket) => ({
    async run({ open, request, ...job }) {
        const { body } = await open();
        const answer = await fetch(address, { method: "POST", body, duplex: "half", headers: { "x-job": encodeURIComponent(JSON.stringify(job)) } });
        if (!answer.ok) throw new Error(`The other server says ${answer.status}.`);
        return { data: new Uint8Array(await answer.arrayBuffer()), ...JSON.parse(decodeURIComponent(answer.headers.get("x-result"))) };
    },
    keep: {
        get: key => bucket.get(key),
        set: (key, result) => bucket.put(key, result),
        delete: key => bucket.delete(key),
    },
    later() {},
});

const here = new Kotsubu();
/** What the other server answers */
export async function work(request) {
    const job = JSON.parse(decodeURIComponent(request.headers.get("x-job")));
    const { data, ...result } = await here.run({ ...job, open: async () => ({ body: request.body, size: 0 }) });
    return new Response(data, { headers: { "x-result": encodeURIComponent(JSON.stringify(result)) } });
}
```

```js
const images = new Kotsubu(elsewhere("https://worker.example/", bucket));
```

## `run(job)`

It's the only function that has to be there. `new Kotsubu().run(job)` does a job right where it's called, so most providers only have to bring the job to another place.

| In a job | |
| --- | --- |
| `task` | `"convert"`, or what else somebody has called: `"optimize"`, `"metadata"` or `"placeholder"`. `"clean"` takes [what a camera has written](serve.md#what-originals-dont-tell) out of an original |
| `open()` | Gives the original: `{ body, size, type }`, with a stream or bytes as `body`. `size` is 0 if nobody knows it. Who needs it again calls it again |
| `options` | Those for [`convert`](api.md#options), also as JSON |
| `formats` | A name for the formats of this `Kotsubu`. `run()` of another one only has to have the same formats |
| `key` | The same for the same work, so that you don't do it twice |
| `hurry` | `true` if somebody waits |
| `request` | That of the visitor, for a place nearby. Without a visitor, there is none |

- **For a picture, it gives `{ data, contentType }`,** and for other tasks what the function with this name gives.
- **With `rough: true` in the result, the same job comes again without `hurry`,** after the answer. Then it can take its time for [a smaller file](serve.md#smaller-files-when-nobody-waits). It gives `null` if there is none, and `undefined` if there was no time. Then somebody asks again ten minutes later.
  This needs `later`.
- For `"clean"`, `data` can be a stream. `null` says that it's not possible for this file, and `undefined` that you don't do such work. Then Kotsubu does it itself.
- `tag` in the result becomes the `ETag`. Without it, Kotsubu makes one from the bytes.
- If it fails, it gets a second try. An error with the `code` of a [`KotsubuError`](api.md#errors) that no second try can change, such as `DECODE_FAILED`, has none. After that, the visitor gets the original.

## Everything else

| | Without it |
| --- | --- |
| `cache` | Results stay in the memory of this process, up to 64 MiB |
| `keep` | [Nothing stays](serve.md#keep-what-is-made) when the cache has forgotten it |
| `later(promise)` | The answer waits for all that usually comes after it, and nobody looks for a smaller file. In a server that goes on, `later() {}` is enough |
| `site(request)` | `fetch(request)` needs `origin` or `source`. With it, it can also be [in front of a website](website.md): this gives what the website has at an address |

### A cache of your own

`cache` and `keep` both have `get(key, request)`, `set(key, response, request)` and `delete(key, request)`, and all of them give promises. Keys are addresses. `get` gives the `Response` as `set` got it, with all headers, or nothing.

- **They may forget anything at any time.** If one fails, everything goes on without it.
- **`cache` has to look at the time:** `Cache-Control` of the `Response` says how long it may stay. Without that, visitors would get an old picture for ever. `keep` is different: it doesn't look at the time, because Kotsubu does. So a plain bucket fits there, as above.
- A key can get a second file later, which is smaller.
- If `keep` takes longer than 0.04 s, Kotsubu also begins to make the picture, and whoever is first has won.

To change only a part of our providers, take the rest from them: `new Kotsubu({ ...node(), cache })`.
