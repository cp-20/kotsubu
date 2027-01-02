// Package kotsubu converts pictures quickly: photos, screenshots, icons, drawings and animations become small WebP, AVIF,
// PNG or JPEG files.
//
//	out, err := kotsubu.Convert(ctx, src, &kotsubu.Options{Width: 360, Height: 360, Quality: 80})
//	// out.Data, out.ContentType, out.Width, out.Height, out.Frames
//
// It reads JPEG, PNG, GIF, WebP, TIFF, BMP and SVG files. It needs neither cgo nor other programs: the C code of Kotsubu is
// inside as a WebAssembly module, which wazero compiles for this computer. That happens once in each process, at the first
// call. WarmUp does it earlier, and Config.CacheDir keeps the result.
package kotsubu

import (
	"context"
	"slices"
	"sync"
)

// MaxInputBytes is the largest size of a file. Up to 8 MiB, there is always enough memory. A larger file is tried, and the error
// is ErrLimitExceeded if it needs too much. BMP files and animated PNG files can only have 8 MiB, and SVG files 1 MiB.
const MaxInputBytes = 32 << 20

// Action tells what Optimize has chosen.
type Action string

const (
	// Encoded is the result of a conversion. Convert always returns it.
	Encoded Action = "encoded"
	// Repacked is a JPEG source with exactly the same pixels, but fewer bytes. It can be larger than the bounds.
	Repacked Action = "repacked"
	// Original is a copy of the source. It can be larger than the bounds.
	Original Action = "original"
	// Shorter is an SVG file without what nobody sees.
	Shorter Action = "svg"
)

// Image is a finished file.
type Image struct {
	// Data belongs to the caller.
	Data        []byte
	Format      Format
	ContentType string
	// The size in pixels, and the number of pictures of an animation. They are 0 unless the Action is Encoded
	// or Repacked.
	Width, Height, Frames int
	Action                Action
}

// Info describes a file.
type Info struct {
	Format      Format
	ContentType string
	ByteLength  int
	// The size that Convert would give to this picture, and the number of pictures of an animation
	Width, Height, Frames int
	// The size of the picture as it is
	OriginalWidth, OriginalHeight int
}

// encoded describes the result of a conversion.
func encoded(out result) *Image {
	return &Image{Data: out.data, Format: out.format, Width: out.width, Height: out.height, Frames: out.frames, Action: Encoded}
}

func (i *Image) finish() (*Image, error) {
	if len(i.Data) == 0 {
		return nil, statusError(statusCodec, nil)
	}
	if i.Action == Original {
		i.Data = slices.Clone(i.Data)
	}
	i.ContentType = contentTypes[i.Format]
	return i, nil
}

// check returns the format of a file, and the options in the form that the module needs.
func check(src []byte, options *Options, op operation) (Format, settings, error) {
	s, err := options.settings(op)
	if err != nil {
		return "", s, err
	}
	switch {
	case len(src) > MaxInputBytes:
		return "", s, &Error{Code: ErrLimitExceeded, Message: "The image has more than 32 MiB."}
	case len(src) == 0:
		return "", s, &Error{Code: ErrInvalidInput, Message: "The image is empty."}
	}
	kind := identify(src)
	switch {
	case kind == "":
		return "", s, &Error{Code: ErrUnsupportedFormat, Message: "Unrecognized image format."}
	case kind == AVIF:
		return "", s, &Error{Code: ErrUnsupportedFormat, Message: "This package can't read AVIF files."}
	case kind == HEIC:
		return "", s, &Error{Code: ErrUnsupportedFormat, Message: "HEIC isn't supported. Make a JPEG file of the photo first."}
	case s.format == SVG && kind != SVG:
		return "", s, &Error{Code: ErrUnsupportedConversion, Message: "Only SVG input can produce SVG."}
	}
	return kind, s, nil
}

// Convert is like the function Convert.
func (e *Engine) Convert(ctx context.Context, src []byte, options *Options) (*Image, error) {
	kind, s, err := check(src, options, convert)
	if err != nil {
		return nil, err
	}
	src, _ = s.cut(src, kind)
	return e.picture(ctx, src, kind, s)
}

func (e *Engine) picture(ctx context.Context, src []byte, kind Format, s settings) (*Image, error) {
	out, err := e.converted(ctx, src, kind, s, draw)
	if err != nil {
		return nil, err
	}
	if out.status != statusSuccess {
		return nil, statusError(out.status, nil)
	}
	return encoded(out).finish()
}

// Optimize is like the function Optimize.
func (e *Engine) Optimize(ctx context.Context, src []byte, options *Options) (*Image, error) {
	kind, s, err := check(src, options, optimize)
	if err != nil {
		return nil, err
	}
	// One frame of an animation is another picture than the source, so that is never the result.
	if part, moves := s.cut(src, kind); moves {
		return e.picture(ctx, part, kind, s)
	}
	return e.smallest(ctx, src, kind, s)
}

// Metadata is like the function Metadata.
func (e *Engine) Metadata(ctx context.Context, src []byte, options *Options) (*Info, error) {
	kind, s, err := check(src, options, metadata)
	if err != nil {
		return nil, err
	}
	out, err := e.measure(ctx, src, kind, s)
	if err != nil {
		return nil, err
	}
	if out.status == statusSuccess && (out.width == 0 || out.height == 0 || out.frames == 0) {
		out.status = statusDecode
	}
	if out.status != statusSuccess {
		return nil, statusError(out.status, nil)
	}
	return &Info{
		Format: kind, ContentType: contentTypes[kind], ByteLength: len(src), Width: out.width, Height: out.height,
		Frames: out.frames, OriginalWidth: out.originalWidth, OriginalHeight: out.originalHeight,
	}, nil
}

// The engine for the functions of this package
var shared struct {
	begin  sync.Once
	ready  chan struct{}
	engine *Engine
	err    error
}

func common(ctx context.Context) (*Engine, error) {
	shared.begin.Do(func() {
		shared.ready = make(chan struct{})
		// This goes on if the first caller doesn't want to wait any longer, because the next one needs it as well.
		go func() {
			defer close(shared.ready)
			shared.engine, shared.err = New(context.Background(), Config{})
		}()
	})
	select {
	case <-shared.ready:
		return shared.engine, shared.err
	case <-ctx.Done():
		return nil, ctx.Err()
	}
}

// WarmUp compiles the code for the functions of this package, so that the first of them doesn't have to. Call it when a
// program starts. It is not necessary. The code that writes AVIF files still waits for the first of them.
func WarmUp(ctx context.Context) error {
	_, err := common(ctx)
	return err
}

// Convert returns the picture in the format of the options, even if the file gets larger than src. An animation stays one, so it can't
// become a JPEG or AVIF file. Without options, the result is a WebP file at quality 90 with the size of the source.
//
// src must not change meanwhile.
// While other conversions have all turns, this waits, and returns the error of ctx when that ends. A conversion that has begun goes on,
// unless the engine is Interruptible.
func Convert(ctx context.Context, src []byte, options *Options) (*Image, error) {
	e, err := common(ctx)
	if err != nil {
		return nil, err
	}
	return e.Convert(ctx, src, options)
}

// Optimize returns the smallest acceptable file: the result of Convert, the original, or for drawings a shorter SVG file. A JPEG source
// can also come back with the same pixels in fewer bytes: up to 70,000 bytes if the new file isn't smaller, or for all sizes with Small or if CPUTime is Unlimited.
// The original and that one can be larger than the bounds. It also comes back if it is too large to convert.
func Optimize(ctx context.Context, src []byte, options *Options) (*Image, error) {
	e, err := common(ctx)
	if err != nil {
		return nil, err
	}
	return e.Optimize(ctx, src, options)
}

// Metadata describes a file. This reads all of a still picture, but only the headers of the frames of an animation. Of the options, only Width and Height are allowed.
func Metadata(ctx context.Context, src []byte, options *Options) (*Info, error) {
	e, err := common(ctx)
	if err != nil {
		return nil, err
	}
	return e.Metadata(ctx, src, options)
}
