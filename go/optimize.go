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
		out, refused, err := e.do(ctx, &e.raster, func(ctx context.Context, m *instance) (result, error) { return m.run(ctx, file, kind, s, needed) })
		if out.vector != nil {
			out.vector = shorterVector(out.vector)
		}
		again := refused && !s.careful
		if err == nil && out.raw != nil {
			var full bool
			out, full, err = e.write(ctx, out, s)
			refused = refused || full
		}
		if err != nil && !errors.Is(err, ErrCodec) {
			return out, err
		}
		if !refused || out.status != statusLimit && out.status != statusDecode && out.status != statusCodec {
			return out, err
		}
		if !again {
			out.status = statusLimit
			return out, nil
		}
		s.careful = true
	}
}

// write makes an AVIF file of pixels, or a lossless WebP file if that is better. The second result tells whether the first one needed too much memory.
func (e *Engine) write(ctx context.Context, raw result, s settings) (result, bool, error) {
	quality := s.quality
	if s.format == AutoFormat {
		quality = s.qualityFor(AVIF)
	}
	out, refused, err := e.do(ctx, &e.avif, func(ctx context.Context, m *instance) (result, error) { return m.still(ctx, raw, quality, s) })
	if err != nil {
		return out, refused, err
	}
	// A drawing keeps these, whatever becomes of its pixels.
	out.vector, out.safe = raw.vector, raw.safe
	if s.format != AutoFormat || raw.raw.most == 0 || len(out.data) <= int(raw.raw.most) {
		return out, refused, nil
	}
	webp, _, err := e.do(ctx, &e.raster, func(ctx context.Context, m *instance) (result, error) { return m.shorter(ctx, raw, s, len(out.data)) })
	if err != nil {
		return result{status: webp.status}, refused, err
	}
	if len(webp.data) > 0 {
		out.data, out.format = webp.data, webp.format
	}
	return out, refused, nil
}

// measure returns the size that a picture would get. For everything but SVG, a still picture needs a tiny conversion, which also checks
// the file. For an animation, the headers of its frames are enough.
func (e *Engine) measure(ctx context.Context, file []byte, kind Format, s settings) (result, error) {
	if kind == SVG {
		return e.attempt(ctx, file, kind, s, 0)
	}
	width, height, covers := s.width, s.height, s.place != nil
	// A JPEG file can't hold an animation, so the module returns before it reads any frame.
	s.format, s.quality, s.width, s.height, s.place = JPEG, 1, 32, 32, nil
	out, err := e.attempt(ctx, file, kind, s, draw)
	if err == nil && out.status == statusConversion {
		var refused bool
		out, refused, err = e.do(ctx, &e.raster, func(ctx context.Context, m *instance) (result, error) { return m.count(ctx, file, kind, s) })
		if refused {
			out.status = statusLimit
		}
	}
	if w, h := out.originalWidth, out.originalHeight; covers && w > 0 && h > 0 {
		out.width, out.height = min(width, part(w, h, width, height)), min(height, part(h, w, height, width))
	} else {
		out.width, out.height = fit(w, h, width, height)
	}
	return out, err
}

// part returns the width of the largest part of a picture with this shape, or its height if the sides of both are exchanged. native/proofs/Rules.lean has the same.
func part(width, height, shapeWidth, shapeHeight int) int {
	w, h, x, y := int64(width), int64(height), int64(shapeWidth), int64(shapeHeight)
	if w*y <= h*x {
		return width
	}
	return max(1, int((2*h*x+y)/(2*y)))
}

// cuts tells whether a result leaves out a part of its source. Then no other file of the source can take its place.
func (s *settings) cuts(r result) bool {
	w, h := r.originalWidth, r.originalHeight
	return s.place != nil && (r.status != statusSuccess || part(w, h, s.width, s.height) != w || part(h, w, s.height, s.width) != h)
}

// cut returns such a result, or its error.
func cut(r result, err error) (*Image, error) {
	if r.status != statusSuccess {
		return nil, statusError(r.status, errors.Unwrap(err))
	}
	return encoded(r).finish()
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

// converted converts a file. With AutoFormat, an animation can get another format than a still picture.
func (e *Engine) converted(ctx context.Context, file []byte, kind Format, s settings, needed int) (result, error) {
	out, err := e.attempt(ctx, file, kind, s, needed)
	if err != nil || out.status != statusConversion || s.moving == nil && s.format != AVIF {
		return out, err
	}
	if s.moving != nil {
		s = *s.moving
	}
	if s.format != AVIF {
		return e.attempt(ctx, file, kind, s, needed)
	}
	out, err = e.movie(ctx, file, kind, s)
	// Too large for an AVIF file, or it should be another one
	if s.instead != nil && err == nil && out.status == statusLimit {
		return e.attempt(ctx, file, kind, *s.instead, needed)
	}
	return out, err
}

// With the usual time, a JPEG source with more bytes isn't repacked. ../src/engine/optimizer.mjs says how long that takes.
const (
	repackAfter = 70_000
	// If nothing else happens
	repackAlone = 90_000
)

// repacked returns the smaller one of best, which is the source or a new encoding, and the source with shorter codes.
func (e *Engine) repacked(ctx context.Context, file []byte, best *Image, s settings, most int) (*Image, error) {
	if effortNames[s.ways>>4&3] == "fast" || float64(len(file)) > float64(most)*s.room() {
		return best.finish()
	}
	// This makes a new file from the same source, so nothing is lost if it fails.
	out, _, err := e.do(ctx, &e.raster, func(ctx context.Context, m *instance) (result, error) { return m.pack(ctx, file, s.ways) })
	if err != nil && !errors.Is(err, ErrCodec) {
		return nil, err
	}
	if err == nil && len(out.data) > 0 && len(out.data) < len(best.Data) {
		best = encoded(out)
		best.Action = Repacked
	}
	return best.finish()
}

// smallest returns the smallest file that keeps what matters: the source, its shorter version or the result of a conversion.
func (e *Engine) smallest(ctx context.Context, file []byte, kind Format, s settings) (*Image, error) {
	if kind == SVG {
		return e.smallestDrawing(ctx, file, s)
	}
	original := &Image{Action: Original, Data: file, Format: kind}
	// A baseline file has to stay one.
	packs := kind == JPEG && s.format != BaselineJPEG && s.shows(JPEG)
	// The numbers of a JPEG file take fewer bytes than its pixels in any lossless file.
	if packs && losslessNames[s.ways>>8&3] == "true" && s.width == 0 && s.height == 0 {
		return e.repacked(ctx, file, original, s, repackAlone)
	}
	out, err := e.converted(ctx, file, kind, s, draw)
	if err != nil && !errors.Is(err, ErrCodec) {
		return nil, err
	}
	if s.cuts(out) {
		return cut(out, err)
	}
	// Also keep a picture that is too large to convert.
	failed := out.status == statusConversion || out.status == statusLimit
	if out.status != statusSuccess && (!failed || !s.shows(kind)) {
		return nil, statusError(out.status, errors.Unwrap(err))
	}
	best := original
	if !s.shows(kind) || len(out.data) > 0 && len(out.data) < len(file) {
		best = encoded(out)
	}
	// Repacking hardly ever saves more than a third. If a new encoding is much smaller, it wins.
	if !packs || best != original && (effortNames[s.ways>>4&3] != "small" || 2*len(best.Data) < len(file)) {
		return best.finish()
	}
	return e.repacked(ctx, file, best, s, repackAfter)
}

func (e *Engine) smallestDrawing(ctx context.Context, file []byte, s settings) (*Image, error) {
	needed := draw | clean
	if s.format == SVG {
		needed = clean
	}
	out, err := e.converted(ctx, file, SVG, s, needed)
	// A drawing that needs too much memory can still become a shorter one.
	if out.status == statusLimit && out.vector == nil && s.shows(SVG) {
		out, err = e.attempt(ctx, file, SVG, s, clean)
	}
	if err != nil && !errors.Is(err, ErrCodec) {
		return nil, err
	}
	if s.cuts(out) {
		return cut(out, err)
	}
	var files []*Image
	// The source may hold scripts or links to other files.
	if out.safe && s.shows(SVG) {
		files = append(files, &Image{Action: Original, Data: file, Format: SVG})
	}
	if out.vector != nil && s.shows(SVG) {
		files = append(files, &Image{Action: Shorter, Data: out.vector, Format: SVG})
	}
	if len(out.data) > 0 {
		files = append(files, encoded(out))
	}
	if len(files) == 0 {
		return nil, statusError(out.status, errors.Unwrap(err))
	}
	// Of two with the same size, the first one wins.
	return slices.MinFunc(files, func(a, b *Image) int { return len(a.Data) - len(b.Data) }).finish()
}
