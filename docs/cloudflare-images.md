# For people who come from Cloudflare Images

[Quick start](../README.md) · [On Cloudflare](cloudflare.md) · [Serve pictures](serve.md)

If your code calls `env.IMAGES`, the binding of [Cloudflare Images](https://developers.cloudflare.com/images/transform-images/bindings/), it can stay. `imagesBinding()` has the same methods:

```js
import { imagesBinding } from "kotsubu/cloudflare-images";
export { Images } from "kotsubu/cloudflare";

export default {
    fetch: (request, env, context) => app.fetch(request, { ...env, IMAGES: imagesBinding({ request }) }, context),
};
```

Name the class `Images` [in your configuration](cloudflare.md). For new code, [`new Kotsubu(cloudflare())`](serve.md) is better: it has a cache, and a smaller file for later visitors.

`input()`, `transform()`, `output()` and `info()` work, and so do `image()`, `contentType()` and `response()` of the result.

- **`transform()` takes** `width`, `height`, `fit` with `scale-down`, `contain`, `cover` and `crop`, and `gravity` with a side, `center` or `{ x, y }`.
- **Pictures never grow.** With Cloudflare, a small picture does for `contain` and `cover`. With `crop`, Cloudflare leaves a small one as it is, and Kotsubu cuts it to the shape.
- **Without `quality`, each picture gets what it needs.** Cloudflare uses 85.
- **Everything else is an error, and never left out in silence:** `blur`, `rotate`, `background`, `draw()`, `text()`, `hosted`, GIF files as results, and so on. Errors have a `code` as those of Cloudflare: 9412 isn't a
  picture, 9402 is too large, 9520 is a format that Kotsubu can't write, and 9432 is something that it can't do.
- **Nothing stays in a cache,** and the smaller file for later visitors doesn't come.
- With `request`, all visitors of a data center share the same objects. Without it, each copy of your Worker has its own ones.
- Without the class `Images`, your Worker converts the pictures in its own time, and the log says so once.
