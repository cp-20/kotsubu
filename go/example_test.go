package kotsubu_test

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"image"
	"image/jpeg"
	"io"
	"log"
	"net/http"

	kotsubu "github.com/cp-20/kotsubu/go"
)

// A drawing, which stands for any file here
var src = []byte(`<svg xmlns="http://www.w3.org/2000/svg" width="640" height="480"><rect width="640" height="480" fill="#39f"/></svg>`)

func Example() {
	out, err := kotsubu.Convert(context.Background(), src, &kotsubu.Options{Width: 360, Height: 360, Quality: 80})
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(out.ContentType, out.Width, out.Height, out.Frames)
	// Output: image/webp 360 270 1
}

func ExampleConvert() {
	out, err := kotsubu.Convert(context.Background(), src, &kotsubu.Options{Format: kotsubu.JPEG, Width: 100})
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(out.Format, out.Width, out.Height)
	// Output: jpeg 100 75
}

func ExampleConvert_errors() {
	_, err := kotsubu.Convert(context.Background(), []byte("This is no picture."), nil)
	if errors.Is(err, kotsubu.ErrUnsupportedFormat) {
		fmt.Println("Please send another kind of file.")
	}
	fmt.Println(err)
	// Output:
	// Please send another kind of file.
	// kotsubu: Unrecognized image format.
}

func ExampleOptimize() {
	out, err := kotsubu.Optimize(context.Background(), src, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(out.Action, out.ContentType, len(out.Data) <= len(src))
	// Output: encoded image/webp true
}

func ExampleOptimize_repacked() {
	// Most programs don't write JPEG files in the shortest way. This keeps all pixels, and says so.
	picture := image.NewGray(image.Rect(0, 0, 300, 200))
	for i := range picture.Pix {
		picture.Pix[i] = byte(i * i >> 7)
	}
	var photo bytes.Buffer
	if err := jpeg.Encode(&photo, picture, nil); err != nil {
		log.Fatal(err)
	}
	out, err := kotsubu.Optimize(context.Background(), photo.Bytes(), &kotsubu.Options{Lossless: kotsubu.Exact})
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(out.Action, out.ContentType, out.Width, out.Height, len(out.Data) < photo.Len())
	// Output: repacked image/jpeg 300 200 true
}

func ExampleConvert_auto() {
	// The format and the quality follow from the picture and from what a browser can show.
	for _, accept := range []string{"image/avif,image/webp,*/*;q=0.8", "*/*"} {
		out, err := kotsubu.Convert(context.Background(), src, &kotsubu.Options{
			Width: 100, Format: kotsubu.AutoFormat, Accept: accept, Quality: kotsubu.AutoQuality,
		})
		if err != nil {
			log.Fatal(err)
		}
		fmt.Println(out.ContentType)
	}
	// Output:
	// image/webp
	// image/png
}

func ExampleMetadata() {
	info, err := kotsubu.Metadata(context.Background(), src, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(info.Format, info.OriginalWidth, info.OriginalHeight)
	// Output: svg 640 480
}

// A server that makes small WebP files of what it gets
func Example_server() {
	http.HandleFunc("POST /", func(w http.ResponseWriter, r *http.Request) {
		src, err := io.ReadAll(http.MaxBytesReader(w, r.Body, kotsubu.MaxInputBytes))
		if err != nil {
			http.Error(w, "The picture is too large.", http.StatusRequestEntityTooLarge)
			return
		}
		out, err := kotsubu.Convert(r.Context(), src, &kotsubu.Options{Width: 800, Quality: 80})
		if err != nil {
			http.Error(w, err.Error(), http.StatusUnprocessableEntity)
			return
		}
		w.Header().Set("Content-Type", out.ContentType)
		w.Write(out.Data)
	})
}
