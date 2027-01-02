package kotsubu

import (
	"bytes"
	"context"
	"errors"
	"image"
	"image/color"
	"image/gif"
	"image/jpeg"
	"image/png"
	"math"
	"math/rand/v2"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// noisy makes a picture with some structure, which is not trivial for any format.
func noisy(w, h int) image.Image {
	random := rand.New(rand.NewPCG(1, 2))
	m := image.NewNRGBA(image.Rect(0, 0, w, h))
	for y := range h {
		for x := range w {
			m.SetNRGBA(x, y, color.NRGBA{uint8(x + random.IntN(20)), uint8(y + random.IntN(20)), uint8(x ^ y), 255})
		}
	}
	return m
}

func pngOf(m image.Image) []byte {
	var b bytes.Buffer
	if err := png.Encode(&b, m); err != nil {
		panic(err)
	}
	return b.Bytes()
}

func jpegOf(m image.Image) []byte {
	var b bytes.Buffer
	if err := jpeg.Encode(&b, m, nil); err != nil {
		panic(err)
	}
	return b.Bytes()
}

// film makes a GIF animation in which a square moves.
func film(w, h, frames int) []byte {
	all := gif.GIF{}
	for i := range frames {
		m := image.NewPaletted(image.Rect(0, 0, w, h), color.Palette{color.NRGBA{40, 90, 160, 255}, color.NRGBA{240, 200, 80, 255}, color.NRGBA{60, 100, 170, 255}})
		for y := range h {
			for x := range w {
				switch {
				case x >= 7*i && x < 7*i+h/3 && y > h/3 && y < 2*h/3:
					m.SetColorIndex(x, y, 1)
				case (x/9+y/7)%2 == 0:
					m.SetColorIndex(x, y, 2)
				}
			}
		}
		all.Image, all.Delay = append(all.Image, m), append(all.Delay, 7)
	}
	var b bytes.Buffer
	if err := gif.EncodeAll(&b, &all); err != nil {
		panic(err)
	}
	return b.Bytes()
}

func TestResultIsReadable(t *testing.T) {
	src := pngOf(noisy(300, 200))
	for _, format := range []Format{PNG, JPEG, BaselineJPEG} {
		out, err := Convert(context.Background(), src, &Options{Width: 150, Format: format})
		if err != nil {
			t.Fatal(err)
		}
		m, name, err := image.Decode(bytes.NewReader(out.Data))
		if err != nil {
			t.Fatal(err)
		}
		if Format(name) != out.Format || out.ContentType != "image/"+name {
			t.Errorf("%s: the result is %s, and says %s and %s", format, name, out.Format, out.ContentType)
		}
		if size := m.Bounds().Size(); size != image.Pt(150, 100) || out.Width != 150 || out.Height != 100 || out.Frames != 1 {
			t.Errorf("%s: %v with %+v", format, size, out)
		}
	}
}

func TestErrors(t *testing.T) {
	picture := pngOf(noisy(20, 20))
	frame := "\x21\xf9\x04\x00\x05\x00\x00\x00,\x00\x00\x00\x00\x01\x00\x01\x00\x00\x02\x02D\x01\x00"
	animation := []byte("GIF89a\x01\x00\x01\x00\x80\x00\x00\xff\xff\xff\x00\x00\x00" + frame + frame + ";")
	diagram := `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 80 32"><foreignObject width="80" height="32"><div xmlns="http://www.w3.org/1999/xhtml">A</div></foreignObject></svg>`
	if kept, err := Optimize(context.Background(), []byte(diagram), nil); err != nil || kept.Action != Original {
		t.Errorf("text in HTML: %v, %v", kept, err)
	}
	if _, err := Optimize(context.Background(), []byte(strings.Replace(diagram, "<foreign", "<script/><foreign", 1)), nil); !errors.Is(err, ErrUnsupportedFormat) || !strings.Contains(err.Error(), "htmlLabels") {
		t.Errorf("text in HTML and a script: %v", err)
	}
	heic := []byte("\x00\x00\x00\x18ftypheic\x00\x00\x00\x00heicmif1")
	for name, c := range map[string]struct {
		file    []byte
		options *Options
		want    ErrorCode
	}{
		"nothing":            {nil, nil, ErrInvalidInput},
		"too much":           {make([]byte, MaxInputBytes+1), nil, ErrLimitExceeded},
		"text":               {[]byte("hello, this is no picture"), nil, ErrUnsupportedFormat},
		"half a picture":     {picture[:len(picture)/2], nil, ErrDecodeFailed},
		"HEIC":               {heic, nil, ErrUnsupportedFormat},
		"text in HTML":       {[]byte(diagram), nil, ErrUnsupportedFormat},
		"negative width":     {picture, &Options{Width: -1}, ErrInvalidOptions},
		"Accept for WebP":    {picture, &Options{Format: WebP, Accept: "image/webp"}, ErrInvalidOptions},
		"auto":               {picture, &Options{Format: "auto"}, ErrInvalidOptions},
		"auto and Accept":    {picture, &Options{Format: "auto", Accept: "image/webp"}, ErrInvalidOptions},
		"large height":       {picture, &Options{Height: 8193}, ErrInvalidOptions},
		"quality":            {picture, &Options{Quality: 101}, ErrInvalidOptions},
		"output":             {picture, &Options{Format: "gif"}, ErrInvalidOptions},
		"output of Optimize": {picture, &Options{Format: SVG}, ErrInvalidOptions},
		"effort":             {picture, &Options{Effort: "none"}, ErrInvalidOptions},
		"lossless JPEG":      {picture, &Options{Format: JPEG, Lossless: true}, ErrInvalidOptions},
		"lossless AVIF":      {picture, &Options{Format: AVIF, Lossless: true}, ErrInvalidOptions},
		"JPEG animation":     {animation, &Options{Format: JPEG}, ErrUnsupportedConversion},
		"large animation":    {film(1600, 1600, 2), &Options{Format: AVIF}, ErrLimitExceeded},
	} {
		out, err := Convert(context.Background(), c.file, c.options)
		var typed *Error
		if out != nil || !errors.Is(err, c.want) || !errors.As(err, &typed) || typed.Code != c.want || typed.Message == "" {
			t.Errorf("%s: %v, %v instead of %s", name, out, err, c.want)
		}
	}
	if _, err := Optimize(context.Background(), picture, &Options{Format: SVG}); !errors.Is(err, ErrUnsupportedConversion) {
		t.Error(err)
	}
	if _, err := Metadata(context.Background(), picture, &Options{Quality: 80}); !errors.Is(err, ErrInvalidOptions) {
		t.Error(err)
	}
}

// Many goroutines share an engine with few turns, and some of them don't want to wait. All results have to be the same.
func TestManyGoroutines(t *testing.T) {
	e, err := New(context.Background(), Config{Concurrency: 3})
	if err != nil {
		t.Fatal(err)
	}
	files := [][]byte{pngOf(noisy(200, 100)), jpegOf(noisy(320, 240)), []byte(`<svg xmlns="http://www.w3.org/2000/svg" width="90" height="60"><circle cx="40" cy="30" r="20" fill="#38d"/></svg>`)}
	var wanted [][]byte
	for _, file := range files {
		out, err := e.Convert(context.Background(), file, nil)
		if err != nil {
			t.Fatal(err)
		}
		wanted = append(wanted, out.Data)
	}
	var all sync.WaitGroup
	for i := range 200 {
		all.Add(1)
		go func() {
			defer all.Done()
			ctx, stop := context.WithCancel(context.Background())
			defer stop()
			if i%4 == 1 {
				ctx, stop = context.WithTimeout(ctx, time.Duration(i)*time.Millisecond/4)
				defer stop()
			}
			file := files[i%len(files)]
			if i%5 == 2 {
				file = file[:len(file)/2]
			}
			out, err := e.Convert(ctx, file, nil)
			switch {
			case errors.Is(err, context.DeadlineExceeded) && i%4 == 1:
			case i%5 == 2:
				var typed *Error
				if err != nil && !errors.As(err, &typed) {
					t.Error(err)
				}
			case err != nil:
				t.Error(err)
			case !bytes.Equal(out.Data, wanted[i%len(files)]):
				t.Error("The result is different when many run at the same time.")
			}
		}()
	}
	all.Wait()
	if n := len(e.raster.idle); n > 3 || n == 0 {
		t.Errorf("%d instances for 3 turns", n)
	}
	if err := e.Close(); err != nil {
		t.Error(err)
	}
	if _, err := e.Convert(context.Background(), files[0], nil); !errors.Is(err, ErrClosed) {
		t.Error(err)
	}
	if err := e.Close(); err != nil {
		t.Error(err)
	}
}

// wazero 1.12.0 compiles i32.rem_u wrongly on arm64 if registers are scarce. This drawing stopped there as a lossless file.
func TestRemainders(t *testing.T) {
	src := []byte(`<svg xmlns="http://www.w3.org/2000/svg" width="90" height="60"><circle cx="40" cy="30" r="20" fill="#38d"/></svg>`)
	for _, quality := range []int{90, 100} {
		if _, err := testEngine(t).Convert(context.Background(), src, &Options{Quality: quality}); err != nil {
			t.Error(err)
		}
	}
}

func TestCancelled(t *testing.T) {
	ctx, stop := context.WithCancel(context.Background())
	stop()
	if _, err := testEngine(t).Convert(ctx, pngOf(noisy(9, 9)), nil); !errors.Is(err, context.Canceled) {
		t.Error(err)
	}
}

// Nobody may get the memory of an engine back while a conversion still uses it.
func TestCloseWaits(t *testing.T) {
	e, err := New(context.Background(), Config{Concurrency: 2})
	if err != nil {
		t.Fatal(err)
	}
	began, end := make(chan struct{}), make(chan struct{})
	go e.do(context.Background(), &e.raster, func(context.Context, *instance) (result, error) {
		close(began)
		<-end
		return result{}, nil
	})
	<-began
	var returned atomic.Int32
	var all sync.WaitGroup
	for range 2 {
		all.Add(1)
		go func() {
			defer all.Done()
			if err := e.Close(); err != nil {
				t.Error(err)
			}
			returned.Add(1)
		}()
	}
	time.Sleep(50 * time.Millisecond)
	if n := returned.Load(); n > 0 {
		t.Errorf("%d calls of Close didn't wait.", n)
	}
	close(end)
	all.Wait()
}

func TestInterruptible(t *testing.T) {
	e, err := New(context.Background(), Config{Interruptible: true, Concurrency: 1})
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	for _, slow := range []struct {
		src     []byte
		options *Options
	}{
		{pngOf(noisy(1500, 1500)), &Options{Effort: Small, Quality: 100}},
		{film(600, 500, 24), &Options{Effort: Small, Format: AVIF}},
	} {
		// The first one also compiles the code.
		if _, err := e.Convert(context.Background(), film(90, 70, 2), slow.options); err != nil {
			t.Fatal(err)
		}
		start := time.Now()
		if _, err := e.Convert(context.Background(), slow.src, slow.options); err != nil {
			t.Fatal(err)
		}
		whole := time.Since(start)
		ctx, stop := context.WithTimeout(context.Background(), whole/10)
		defer stop()
		start = time.Now()
		if _, err := e.Convert(ctx, slow.src, slow.options); !errors.Is(err, context.DeadlineExceeded) {
			t.Errorf("%v after %v of %v", err, time.Since(start), whole)
		}
		if took := time.Since(start); took > whole/2 {
			t.Errorf("It went on for %v of %v.", took, whole)
		}
	}
	if _, err := e.Convert(context.Background(), pngOf(noisy(9, 9)), nil); err != nil {
		t.Error(err)
	}
}

// Those who never write an AVIF file don't pay for it.
func TestAVIF(t *testing.T) {
	e, err := New(context.Background(), Config{Concurrency: 4})
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	src := pngOf(noisy(300, 200))
	if _, err := e.Convert(context.Background(), src, nil); err != nil {
		t.Fatal(err)
	}
	if e.avif.code != nil {
		t.Error("A WebP file needed the code for AVIF.")
	}
	files := make([][]byte, 8)
	var all sync.WaitGroup
	for i := range files {
		all.Add(1)
		go func() {
			defer all.Done()
			out, err := e.Convert(context.Background(), src, &Options{Width: 150, Accept: "image/avif", Quality: AutoQuality})
			if err != nil {
				t.Error(err)
				return
			}
			if out.Format != AVIF || out.ContentType != "image/avif" || out.Width != 150 || out.Height != 100 || out.Frames != 1 || identify(out.Data) != AVIF {
				t.Errorf("%s, %s, %d × %d", out.Format, out.ContentType, out.Width, out.Height)
			}
			files[i] = out.Data
		}()
	}
	all.Wait()
	for _, file := range files {
		if !bytes.Equal(file, files[0]) {
			t.Error("The first AVIF files at the same time are different.")
		}
	}
	// It can't become a source.
	if _, err := e.Convert(context.Background(), files[0], nil); !errors.Is(err, ErrUnsupportedFormat) {
		t.Error(err)
	}
}

// An animation needs both modules at the same time. With one turn, nobody may wait for a second one.
func TestAVIFAnimations(t *testing.T) {
	src := film(160, 120, 8)
	var wanted []byte
	for _, concurrency := range []int{1, 3} {
		e, err := New(context.Background(), Config{Concurrency: concurrency})
		if err != nil {
			t.Fatal(err)
		}
		var all sync.WaitGroup
		files := make([][]byte, 12)
		for i := range files {
			all.Add(1)
			go func() {
				defer all.Done()
				if i%3 == 2 {
					// This one ends in the middle of the frames.
					if _, err := e.Convert(context.Background(), src[:len(src)*2/3], &Options{Format: AVIF}); !errors.Is(err, ErrDecodeFailed) {
						t.Error(err)
					}
					return
				}
				out, err := e.Convert(context.Background(), src, &Options{Width: 120, Accept: "image/avif,image/webp", Quality: AutoQuality})
				if err != nil {
					t.Error(err)
					return
				}
				if out.Format != AVIF || out.Width != 120 || out.Height != 90 || out.Frames != 8 || identify(out.Data) != AVIF {
					t.Errorf("%s with %d frames, %d × %d", out.Format, out.Frames, out.Width, out.Height)
				}
				files[i] = out.Data
			}()
		}
		all.Wait()
		if wanted == nil {
			wanted = files[0]
		}
		for i, file := range files {
			if i%3 != 2 && !bytes.Equal(file, wanted) {
				t.Error("The animations are different when many are made at the same time.")
			}
		}
		if n, m := len(e.raster.idle), len(e.avif.idle); n == 0 || n > concurrency || m == 0 || m > concurrency {
			t.Errorf("%d and %d instances for %d turns", n, m, concurrency)
		}
		if err := e.Close(); err != nil {
			t.Error(err)
		}
	}
}

func TestDataBelongsToCaller(t *testing.T) {
	src := []byte(`<svg xmlns="http://www.w3.org/2000/svg"><path d="M0 0h9v9z"/></svg>`)
	out, err := Optimize(context.Background(), src, nil)
	if err != nil {
		t.Fatal(err)
	}
	before := bytes.Clone(src)
	for i := range out.Data {
		out.Data[i] = 0
	}
	if !bytes.Equal(src, before) {
		t.Errorf("Optimize (%s) returns the memory of the source.", out.Action)
	}
}

func TestIdleInstancesGoAway(t *testing.T) {
	e, err := New(context.Background(), Config{Concurrency: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	for range 2 {
		if _, err := e.Convert(context.Background(), pngOf(noisy(9, 9)), &Options{Format: AVIF}); err != nil {
			t.Fatal(err)
		}
		for i, from := range []*module{&e.raster, &e.avif} {
			e.trim()
			if len(from.idle) != 1 || e.clean == nil {
				t.Fatalf("%d instances of module %d rest, %v", len(from.idle), i, e.clean)
			}
			from.idle[0].since = time.Now().Add(-longestRest)
			e.trim()
			if len(from.idle) != 0 || (e.clean == nil) != (i == 1) {
				t.Fatalf("%d instances of module %d rest, %v", len(from.idle), i, e.clean)
			}
		}
	}
}

// A file with the best compression that needs much memory must not stop others from working.
func TestTooLarge(t *testing.T) {
	e := testEngine(t)
	var file bytes.Buffer
	if err := (&png.Encoder{CompressionLevel: png.BestSpeed}).Encode(&file, image.NewGray(image.Rect(0, 0, 9000, 9000))); err != nil {
		t.Fatal(err)
	}
	src := file.Bytes()
	if _, err := e.Convert(context.Background(), src, nil); !errors.Is(err, ErrLimitExceeded) {
		t.Error(err)
	}
	out, err := e.Optimize(context.Background(), src, nil)
	if err != nil || out.Action != Original || !bytes.Equal(out.Data, src) {
		t.Errorf("%v, %v", out, err)
	}
	if _, err := e.Convert(context.Background(), pngOf(noisy(9, 9)), nil); err != nil {
		t.Error(err)
	}
}

func FuzzConvert(f *testing.F) {
	f.Add(pngOf(noisy(20, 10)), uint8(20), uint8(0), uint8(80))
	f.Add(jpegOf(noisy(20, 10)), uint8(5), uint8(1), uint8(100))
	f.Add([]byte("GIF89a\x01\x00\x01\x00\x80\x00\x00\xff\xff\xff\x00\x00\x00,\x00\x00\x00\x00\x01\x00\x01\x00\x00\x02\x02D\x01\x00;"), uint8(0), uint8(2), uint8(90))
	f.Add([]byte(`<svg xmlns="http://www.w3.org/2000/svg" width="9" height="9"><path d="M0 0h9v9z" fill="#ff0000"/></svg>`), uint8(9), uint8(3), uint8(0))
	f.Add(film(30, 20, 3), uint8(20), uint8(4), uint8(60))
	f.Fuzz(func(t *testing.T, src []byte, width, kind, quality uint8) {
		formats := []Format{WebP, PNG, JPEG, BaselineJPEG, AVIF}
		o := &Options{Width: int(width), Quality: int(quality), Format: formats[kind%5], Effort: []Effort{Fast, Balanced, Small}[kind/5%3]}
		ctx := context.Background()
		_, first := Convert(ctx, src, o)
		_, second := Optimize(ctx, src, o)
		_, third := Metadata(ctx, src, nil)
		for _, err := range []error{first, second, third} {
			var typed *Error
			if err != nil && !errors.As(err, &typed) || errors.Is(err, ErrCodec) {
				t.Errorf("%v", err)
			}
		}
	})
}

func TestEffort(t *testing.T) {
	for _, c := range []struct {
		limit time.Duration
		want  float64
	}{
		{0, 1}, {10 * time.Millisecond, 1},
		{1, 0.01}, {149 * time.Microsecond, 0.01}, {150 * time.Microsecond, 0.02}, {25 * time.Millisecond, 2.5}, {unlimited, math.Inf(1)}, {unlimited - 1, math.Inf(1)}, {time.Hour, math.Inf(1)},
	} {
		if s := (settings{ways: timeWays(c.limit)}); s.room() != c.want {
			t.Errorf("%v: %v times the usual limit instead of %v", c.limit, s.room(), c.want)
		}
	}
	// A new encoding of this file is larger, and its source has too many bytes for the usual time.
	file := jpegOf(noisy(1000, 700))
	for effort, action := range map[Effort]Action{"": Original, Fast: Original, Balanced: Repacked, Small: Repacked} {
		out, err := Optimize(context.Background(), file, &Options{Format: JPEG, Quality: 100, Effort: effort})
		if err != nil || len(file) < repackAfter {
			t.Fatal(err, len(file))
		}
		if out.Action != action {
			t.Errorf("%v: %s instead of %s", effort, out.Action, action)
		}
	}
}
