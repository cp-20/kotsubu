package kotsubu

import (
	"context"
	"errors"
	"slices"
)

type operation int

const (
	convert operation = iota
	optimize
	metadata
)

// attempt converts a file, and once more with less memory if it doesn't fit.
func (e *Engine) attempt(ctx context.Context, file []byte, kind Format, s settings, needed int) (result, error) {
	for {
		out, refused, err := e.do(ctx, func(ctx context.Context, m *instance) (result, error) { return m.run(ctx, file, kind, s, needed) })
		if out.vector != nil {
			out.vector = shorterVector(out.vector)
		}
		if err != nil && !errors.Is(err, ErrCodec) {
			return out, err
		}
		if !refused || out.status != statusLimit && out.status != statusDecode && out.status != statusCodec {
			return out, err
		}
		if s.careful {
			out.status = statusLimit
			return out, nil
		}
		s.careful = true
	}
}

// measure returns the size that a picture would get. For everything but SVG, that needs a tiny conversion, which also checks
// the file and counts its frames.
func (e *Engine) measure(ctx context.Context, file []byte, kind Format, s settings) (result, error) {
	if kind == SVG {
		return e.attempt(ctx, file, kind, s, 0)
	}
	width, height := s.width, s.height
	s.format, s.quality, s.width, s.height = WebP, 1, 32, 32
	out, err := e.attempt(ctx, file, kind, s, draw)
	out.width, out.height = fit(out.originalWidth, out.originalHeight, width, height)
	return out, err
}

// fit returns the largest size with the same proportions that is within the bounds. A bound of 0 doesn't count.
func fit(width, height, mostWidth, mostHeight int) (int, int) {
	if mostWidth == 0 || mostWidth > width {
		mostWidth = width
	}
	if mostHeight == 0 || mostHeight > height {
		mostHeight = height
	}
	if width == 0 || height == 0 {
		return 0, 0
	}
	// The products can be too large for an int with 32 bits.
	w, h, x, y := int64(width), int64(height), int64(mostWidth), int64(mostHeight)
	if x*h <= y*w {
		return mostWidth, max(1, int(h*x/w))
	}
	return max(1, int(w*y/h)), mostHeight
}

// smallest returns the smallest file that keeps what matters: the source, its shorter version or the result of a conversion.
func (e *Engine) smallest(ctx context.Context, file []byte, kind Format, s settings) (*Image, error) {
	needed := draw | clean
	if s.format == SVG {
		needed = clean
	}
	out, err := e.attempt(ctx, file, kind, s, needed)
	if err != nil && !errors.Is(err, ErrCodec) {
		return nil, err
	}
	var files []*Image
	original := &Image{Action: Original, Data: file, Format: kind}
	if kind != SVG {
		// Also keep a picture that is too large to convert.
		if out.status == statusConversion || out.status == statusLimit {
			return original.finish()
		}
		files = append(files, original)
	} else {
		// A drawing that needs too much memory can still become a shorter one.
		if out.status == statusLimit && out.vector == nil {
			if out, err = e.attempt(ctx, file, kind, s, clean); err != nil && !errors.Is(err, ErrCodec) {
				return nil, err
			}
		}
		// The source may hold scripts or links to other files.
		if out.safe {
			files = append(files, original)
		}
		if out.vector != nil {
			files = append(files, &Image{Action: Shorter, Data: out.vector, Format: SVG})
		}
	}
	if len(out.data) > 0 {
		files = append(files, encoded(out, s.format))
	}
	if len(files) == 0 || kind != SVG && out.status != statusSuccess {
		return nil, statusError(out.status, errors.Unwrap(err))
	}
	// Of two with the same size, the first one wins.
	return slices.MinFunc(files, func(a, b *Image) int { return len(a.Data) - len(b.Data) }).finish()
}
