# Kotsubu for Go

Make thumbnails and convert images to WebP, AVIF, JPEG or PNG. Animated GIFs stay animated. There is no cgo and nothing
else to install: the C code of [Kotsubu](https://github.com/cp-20/kotsubu) is inside as WebAssembly, which
[wazero](https://wazero.io) runs. The results have the same bytes as those of the npm package.

```sh
go get github.com/cp-20/kotsubu/go
```

This needs Go 1.25 or newer. It takes a version of wazero that is newer than its release 1.12.0, which has [a mistake on
arm64](https://github.com/tetratelabs/wazero/pull/2508) that stops some conversions. So don't replace it with that one.

```go
import kotsubu "github.com/cp-20/kotsubu/go"

out, err := kotsubu.Convert(ctx, src, &kotsubu.Options{Width: 360, Height: 360})
if err != nil {
	return err
}
// out.Data, out.ContentType, out.Width, out.Height, out.Frames
```

The picture fits inside of 360 × 360 pixels, and only SVG files grow. `nil` instead of the options
means WebP in the same size, with the quality that this picture needs to look good.

For a banner, or for tiles of one shape, cut off what is too much. `Position` says which part stays. People's heads are rarely in the middle, so take a place a bit above
it for them: [how to choose it](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#cut-to-a-shape).

```go
&kotsubu.Options{Width: 1200, Height: 400, Fit: kotsubu.Cover, Position: &kotsubu.Position{X: 0.5, Y: 0.3}}
```

| Function | Result |
| --- | --- |
| `Convert` | A new file in the format of the options, even if it is larger than the source |
| `Optimize` | The smallest of the original, a new file and, for SVG, a shorter drawing. A JPEG source can also come back [with the same pixels in fewer bytes](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#repacked-jpeg-files). That one and the original can be larger than the bounds. |
| `Metadata` | Format, dimensions and number of frames |

It reads JPEG, PNG, GIF, WebP, TIFF, BMP and SVG files up to 32 MiB (BMP and animated PNG: 8 MiB, SVG: 1 MiB), and writes WebP, AVIF, JPEG and PNG.
**It can't read AVIF.** The npm package can. Nothing of Kotsubu [reads HEIC](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#heic-photos).

## Smaller files

With the header `Accept`, each picture gets the format that is probably the smallest. The quality is always the one that this picture
needs, unless you set a number: `Quality: 90` keeps small details, too, and makes files 1.5 to 2 times as large.

```go
out, err := kotsubu.Convert(ctx, src, &kotsubu.Options{
	Width: 800, Accept: r.Header.Get("Accept"),
})
w.Header().Set("Content-Type", out.ContentType)
w.Header().Set("Vary", "Accept")
```

- If the header names AVIF and WebP, photos usually become AVIF, and drawings and small pictures WebP. Opaque animations become AVIF,
  which makes recordings of screens half as large. Transparent ones become WebP, because Safari on older iPhones and Macs shows them wrong as AVIF.
- **On a server, add `Effort: kotsubu.Balanced`.** Without it, a photo or an animation stays WebP if AVIF would probably take too long for a free
  Cloudflare Worker, and `Optimize` leaves large JPEG files as they are. A server has no such limit, but both packages make the same files.
  For the smallest files, take `kotsubu.Small`, which needs up to 25 times as long for a photo.
- With only one of them, the result has that format. Without a header, it is WebP.
- With neither, it is JPEG for photos, PNG for transparent pictures and animations, and the smaller one for drawings.
- A still WebP file gets a quality from 50 to 80, an AVIF file one from 55 to 69, and other files a fixed one.
  [How it works](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#one-look-for-all-pictures)

With `Still: true`, an animation becomes a still picture of its first frame, such as for a list. That is much faster, because nothing reads the others.
`Frame: 10` takes a later one, or the last one if there are fewer, but then all frames before it have to be read.

What `Optimize` has chosen is in `out.Action`: `Encoded`, `Repacked`, `Original` or `Shorter`.

## In a server

```go
package main

import (
	"errors"
	"io"
	"log"
	"net/http"

	kotsubu "github.com/cp-20/kotsubu/go"
)

func thumbnail(w http.ResponseWriter, r *http.Request) {
	src, err := io.ReadAll(http.MaxBytesReader(w, r.Body, kotsubu.MaxInputBytes))
	if err != nil {
		http.Error(w, "The image is too large.", http.StatusRequestEntityTooLarge)
		return
	}
	out, err := kotsubu.Convert(r.Context(), src, &kotsubu.Options{Width: 360, Height: 360})
	switch {
	case errors.Is(err, kotsubu.ErrUnsupportedFormat):
		http.Error(w, "Please send a JPEG, PNG, GIF, WebP, TIFF, BMP or SVG file.", http.StatusUnsupportedMediaType)
	case err != nil:
		http.Error(w, err.Error(), http.StatusUnprocessableEntity)
	default:
		w.Header().Set("Content-Type", out.ContentType)
		w.Write(out.Data)
	}
}

func main() {
	http.HandleFunc("POST /", thumbnail)
	log.Fatal(http.ListenAndServe("localhost:8080", nil))
}
```

```sh
curl --data-binary @photo.jpg localhost:8080 -o thumbnail.webp
```

- **The first call compiles the code**, which takes about half a second of CPU time. `kotsubu.WarmUp(ctx)` does that when your
  program starts. For programs that start often, `Config.CacheDir` keeps the compiled code: then it takes about 25 ms.
- **The first AVIF file also compiles some code**, for 40 ms with four CPUs and 80 ms with one.
- **After that, a conversion takes about 1.8 times as long as with the npm package in Node.js**, and twice as long for an AVIF file or an
  animation, measured on one CPU of an AMD EPYC 9V74.
- Any number of goroutines can call these functions. As many conversions run at the same time as `GOMAXPROCS` says, and
  the others wait until it's their turn or `ctx` ends. A conversion that has begun goes on to its end. An
  engine with `Interruptible: true` stops it, but all its conversions take two to four times as long.
- Each conversion needs up to 64 MiB of memory, and up to 128 MiB if it writes an AVIF file. Most need much less: a program that converts photos
  one after the other has about 30 MB for results of 360 pixels. At 2000 pixels, it's 41 MB for WebP files and 74 for AVIF files at Q80.
  Recordings of screens with 1000 pixels need 38 MB as WebP, and 63 as AVIF.
  For fewer conversions at the same time, make an engine of your own:

```go
engine, err := kotsubu.New(ctx, kotsubu.Config{Concurrency: 2, CacheDir: "/var/cache/my-service"})
out, err := engine.Convert(ctx, src, nil)
```

- wazero compiles for amd64 and arm64. On other processors with 64 bits it interprets the code, which is much slower. With 32 bits,
  this package doesn't work.
- `Optimize` is no sanitizer for SVG files. For drawings of strangers, prefer `Convert`.

## Options and errors

[The documentation of the package](https://pkg.go.dev/github.com/cp-20/kotsubu/go) has all of them. They have the same names and
defaults as in [the JavaScript API](https://github.com/cp-20/kotsubu/blob/main/docs/api.md), which also explains when each one helps
and how large a picture can be. Every error is a `*kotsubu.Error` or that of your `ctx`, and `errors.Is` finds its kind, such as
`kotsubu.ErrDecodeFailed`.

## What is proven

[Many parts of the C code have proofs](https://github.com/cp-20/kotsubu/blob/main/docs/correctness.md). They are about the module
of the npm package and its C code. The one in here comes from the same C code, but has other instructions in place of relaxed SIMD,
which wazero doesn't know. No proof covers these. Tests compare the results of both packages byte for byte.

## License

[MIT](LICENSE). [THIRD_PARTY.txt](THIRD_PARTY.txt) has the notices for the parts of others in `raster.wasm` and `avif.wasm`.
