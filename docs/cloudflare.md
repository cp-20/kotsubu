# On Cloudflare

[Quick start](../README.md) · [Serve pictures](serve.md) · [Whole websites](website.md) · [What fits into 10 ms](limits.md) · [For code of Cloudflare Images](cloudflare-images.md)

`cloudflare()` makes every picture in a [Durable Object](https://developers.cloudflare.com/durable-objects/). It has 30 s
of CPU time for each, also on the free plan, where a Worker has 10 ms. [What we measured there](limits.md#large-pictures-on-the-free-plan)

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default {
    fetch(request, env) {
        const name = new URL(request.url).pathname.slice(1);
        return images.fetch(request, { source: () => env.BUCKET.get(name), widths: [400, 800, 1600] });
    },
};
```

The configuration only needs the name of the class, and no binding for it. If you have migrations already, add one with a new tag:

```json
{
    "main": "index.js",
    "compatibility_date": "2026-12-01",
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

- **Call `new Kotsubu(…)` at the top level,** and not inside of `fetch`. The objects run the same file, and find the same formats there.
- **Without the class `Images`, the Worker makes the pictures itself.** On the free plan, most need more time than it has, and visitors get an error. The log says so once.
- `images.convert()`, `optimize()`, `metadata()` and `placeholder()` also work in an object, for example for a file that somebody sends.
- `cloudflare({ keep: true })` [keeps the results](serve.md#keep-what-is-made) when the cache has forgotten them.

## How it works

- **Each data center has four objects for its visitors,** and the same picture always goes to the same one. So it's only converted once if many
  visitors want it at the same time. Each of them has to start once, which takes about 0.25 s. Of 24 visitors who came one after another to objects that hadn't started yet, 4 waited for more than 0.2 s.
- **An object starts while the source is on its way.** The Worker calls it before it asks for the source, unless it has answered this Worker in the last 30 s. On 2027-01-02, we asked for new photos in ten data centers, twice
  after 12 minutes without any visitor. With a source that answered after 0.15 s, the picture was there 78 ms after that in the median, and not 127. With one that answered after 0.02 s, it was 115 ms instead of 130. Of ten visitors, the slowest
  waited as long as before after such a rest. This is one more request to an object for such a picture, also if there is no source at this address, and [the free plan has 100,000 a day](limits.md#large-pictures-on-the-free-plan). Nothing starts early for an address that ends with `.gif`. Other large
  animations get another object than the one that has started, because nobody knows before the answer of the source that it's one.
- **Large animations have 16 objects of their own,** so that photos on the same page don't wait for them: a GIF file can need several seconds, and no still picture of ours took more than 0.2 s. These are GIF files, and animated WebP,
  AVIF and PNG files, with 256 KiB or more. For a GIF file, the `Content-Type` of the source says that, and for most others its first bytes do. They use the same class, so your configuration doesn't need
  anything else.
- **If an object can't start, or hasn't after 0.7 s, the next one gets the same picture,** and the first one that starts makes it. The source is opened again for that. This helps
  [in the first half minute of a new Worker](limits.md#the-first-half-minute-of-a-new-worker). Files above 8 MiB wait for their object, because they would come twice, and so does everybody whose object has started.
- **An object has time, so files with `effort: "small"` [come later](serve.md#smaller-files-when-nobody-waits).** Each object has another one next to it for that, so no visitor waits for such a file. A picture needs one call of
  both. The cache only gets one file, the
  better one, because that takes about half of the time of the Worker. Until then, the first object gives its file to everybody. If the second one hasn't started after 20 s, the cache gets the first one [for ten minutes](serve.md#ten-minutes-later). On a slower
  computer, that happened to up to 6 of the 30 pictures above.
- **With more time, some pictures become another kind of file.** Within 10 ms, 63 of these pictures with 360 pixels, and 202 with 1000, become WebP files, and most of them keep all or nearly all
  colors. They are drawings and parts of screens. An object makes AVIF files with losses from them, because these are at least a sixth smaller. If no pixel may change, set `lossless: true`.
- **Large JPEG files become small ones while they come.** So they are never in memory as a whole, and can have 256 MiB. Objects that share a thread read four of them at the same time, and the next ones wait. Progressive files, and those with
  results above 4 megapixels, need all of their bytes first. They can have 32 MiB, as all other formats.
- **GIF files only become pictures when all of their bytes are there.** A large one can need several seconds of CPU time. In trials where they began early, pieces of other files waited so long
  that Cloudflare ended the object, also with 16 objects only for them.
- **Many large GIF files at once still take a while.** With 30 of them, of 2.8 to 7.3 MiB, half of the files took more than 4.4 s on 2027-01-02, in Japan, the USA and Germany, and the slowest one 17 s. On top of that comes the way to the visitor.
  All 480 files of this trial became pictures. With version 0.19.0, where all pictures took the same four objects, a few stayed as they were, because requests had waited too long for an object. That can still happen.
- **Other files above 8 MiB come one after another** in all objects that share a thread. Such a file can need most of the 128 MB that Cloudflare gives. The
  others wait, and nobody reads them before. If a source doesn't say its `Content-Length`, it waits after the first 8 MiB, and if it has more than it says, after that.
- **An object reads at most 16 MiB of other sources at once,** because they all stay in memory until their picture is ready. The next ones wait, one after another, and nobody reads them before. Objects that share a thread have at most
  32 MiB together, with the sources that wait for a second file. 60 recordings and 60 photos of 7 MB each, all at once for 20 objects in one thread, needed up to 112 MB in three tries, of the 128 that Cloudflare gives. A source
  without a `Content-Length` counts as 8 MiB. So send this header, above all for a page with many pictures. If nothing moves for 10 s, for example because a connection hangs, the next one comes anyway.
- **The cache needs a domain of your own.** Cloudflare doesn't promise it for `workers.dev`. The first files stayed there when we tried it on 2027-01-02, but second files don't come there. [Shared results](#visitors-from-many-cities) work on both.
- **The Worker stays small in time, not in bytes.** It starts in about 20 ms on Cloudflare, because it compiles no codec before a picture needs it. It only
  runs its own code once, so that the first visitor doesn't pay for that. Its codecs are those of the entry that you take `Kotsubu` from, so with `kotsubu/lite` it's [about a third smaller](../README.md#choose-an-entry-point).

## Visitors from many cities

The cache of Cloudflare belongs to one data center, and there are hundreds of them. Each makes the same picture again for its first visitor. With `Pictures`, data centers near each other share their results. Export this class, too:

```js
export { Images, Pictures } from "kotsubu/cloudflare";
```

Then turn [Workers Cache](https://developers.cloudflare.com/workers/cache/) on for it, and only for it. This needs Wrangler 4.107.0 or newer:

```json
"exports": { "Pictures": { "type": "worker", "cache": { "enabled": true } } }
```

`cloudflare()` finds it by itself. `kotsubu/vinext` and `kotsubu/opennext` have this class, too, and if a module of ours is your main module, as with Astro, it's exported already. In `cloudflare.config.ts`, the line is `Pictures: exports.worker({ cache: { enabled: true } })`.

**This is for websites with visitors from many cities. If nearly all of yours are near the same data center, hardly anything changes.** We tried it on Cloudflare on 2027-01-02, from 25 data centers in five regions, just after an upload or some minutes later:

| The first visitor in a data center waits | Without `Pictures` | With it |
| --- | ---: | ---: |
| Somebody nearby has the picture, 36 times | 117 ms, and 1 of 10 more than 295 ms | 54 ms, 112 ms |
| The same with a photo of 5 MB, 17 times | 347 ms, 598 ms | 103 ms, 141 ms |
| Nobody nearby has it, 21 times | 133 ms, 238 ms | 169 ms, 411 ms |

- **Your own code runs first, for every request.** So if it decides who may see a picture, it still does. Nothing with `private`, `no-cache` or `no-store` in `Cache-Control` is shared.
- **The first visitor of a region waits for about 0.04 s more.** That's how long this looks for somebody nearby before it also begins to make the picture. North America, Europe and Asia each made their own file.
- **Others get [the smaller file](serve.md#smaller-files-when-nobody-waits) at once.** It's shared when it's ready, which takes at least half a second, and up to about 20 s while new pictures are made all the time. Who comes sooner makes the picture again.
- **If there was no time or no room for a smaller file, the first one is shared, but only for ten minutes.** After that, each data center that has it [makes a smaller one](serve.md#ten-minutes-later), and shares that.
- **Nobody gets half a picture.** Only whole files are shared. If one doesn't arrive as a whole, the picture is made again.
- **It can cost more.** Every new picture of a data center needs one or two requests more, and one more of an object. And Cloudflare says that [with Workers Cache, requests for static files count, too](https://developers.cloudflare.com/workers/cache/#pricing), which are free
  otherwise. We couldn't find out if that is also so if it's only on for `Pictures`. A page has many such files, and the free plan has 100,000 requests a day. So this is off unless you turn it on.
- Each upload of your Worker begins with nothing to share. [`"cross_version_cache": true`](https://developers.cloudflare.com/workers/cache/configuration/#cross-version-caching) changes that.
- On your own computer, there is no Workers Cache, and everything works as without it.

## Workers Cache in front of your Worker

Workers Cache can also answer before your Worker runs. **Don't turn it on for a Worker with `cloudflare()`.** It would keep the first file, and nobody would get [the smaller one](serve.md#smaller-files-when-nobody-waits). It also keeps every other answer, and nobody is
asked who may see a picture. For data centers that share their results, turn it on [for `Pictures` only](#visitors-from-many-cities).
