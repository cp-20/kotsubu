package kotsubu

import (
	"context"
	"errors"
	"slices"

	"github.com/tetratelabs/wazero/api"
)

// price says how many milliseconds an animation takes: some, and more for each 100,000 bytes of the source, and for each million pixels
// of all frames of the result.
type price struct{ all, size, area float64 }

func (p price) of(size, pixels int) float64 {
	return p.all + p.size*float64(size)/1e5 + p.area*float64(pixels)/1e6
}

// The numbers are for the npm package, so that both make the same files. ../src/engine/pick.mjs says where they come from.
const (
	enoughTime = 5
	// With so few pixels in all frames, a WebP file is smaller.
	fewPixels = 30000
	// Up to the usual limit, no animation above one of these becomes AVIF: its frames, and what they count together before and after they are resized
	manyFrames, manyBefore, manyAfter = 1000, 1 << 26, 1 << 24
)

// What all frames of an animation count together, see "Limits for results" in ../docs/api.md
type sums struct{ frames, before, after int }

// times tells how many times one of the numbers above there is.
func (n sums) times() float64 {
	return max(float64(n.frames)/manyFrames, float64(n.before)/manyBefore, float64(n.after)/manyAfter)
}

// movieWays returns the options for an AVIF animation. With so many pixels, the effort Small is the usual one, see ../src/engine/pick.mjs.
func movieWays(ways uint32, all sums) uint32 {
	if (all.before > 1<<28 || all.after > 1<<26) && effortNames[ways>>4&3] == "small" {
		return ways &^ (3 << 4)
	}
	return ways
}

// staysWebP tells whether an animation should be a WebP file and not an AVIF file, if it can be both. pixels are those of all frames of the result as
// whole pictures, and there is so many times the usual time.
func staysWebP(kind Format, size, pixels int, all sums, room float64) bool {
	webp, avif := price{0, 0.9, 6.7}, price{0, 4.5, 15}
	if kind == GIF {
		webp, avif = price{1.1, 2, 0.06}, price{0.5, 6.3, 0.9}
	}
	return pixels <= fewPixels || avif.of(size, pixels) > enoughTime*room && (webp.of(size, pixels) <= enoughTime*room || all.times() > max(1, room))
}

// movie writes an AVIF file of an animation. The status is also statusLimit if s.instead is the better format: for transparent pixels, or for so many
// pixels that a WebP file is the better choice.
func (e *Engine) movie(ctx context.Context, file []byte, kind Format, s settings) (out result, err error) {
	for {
		var full bool
		// Both instances belong to one turn. If each waited for its own, all could wait for each other.
		refused, err := e.turn(ctx, func() (bool, error) {
			_, refused, err := e.step(ctx, &e.raster, func(ctx context.Context, from *instance) (result, error) {
				var err error
				out, full, err = e.step(ctx, &e.avif, func(ctx context.Context, to *instance) (result, error) { return moving(ctx, from, to, file, kind, s) })
				return out, err
			})
			return refused, err
		})
		if err != nil && !errors.Is(err, ErrCodec) || !refused && !full || err == nil && out.status == statusSuccess {
			return out, err
		}
		if !refused || s.careful {
			return result{status: statusLimit}, nil
		}
		// An instance that has done nothing else can have more room.
		s.careful = true
	}
}

// An animation that raster reads, one frame after the other
type source struct {
	*instance
	view reader
	// The module writes its words to the start of this block. The file is behind them, and stays there until the end.
	block, handle uint32
	readers       [3]api.Function
}

// How many bytes the words need that open and next write
const wordBytes = 48

func (f *source) word(i uint32) uint32 { return f.view.word(f.block + 4*i) }

// open returns a status of the module if it refuses the file. Then there is nothing to close but the block.
func (f *source) open(ctx context.Context, file []byte, kind Format, s settings) (status uint32, err error) {
	f.readers = f.movie
	if kind == GIF {
		f.readers = f.gif
	}
	if f.block, err = f.copyIn(ctx, make([]byte, wordBytes), file); err != nil || f.block == 0 {
		return statusLimit, err
	}
	width, height := s.bounds()
	f.handle, err = call(ctx, f.readers[0], uint64(f.block+wordBytes), uint64(len(file)), width, height, uint64(f.block), uint64(s.quality))
	if f.handle == 0 && err == nil {
		status, err = f.word(0), f.view.err
	}
	return status, err
}

// next returns where the pixels of a frame are, how long it stays, and which rows are different from the last one. Without pixels, the
// time is a status.
func (f *source) next(ctx context.Context, i int) (at, ms uint32, changed rows, err error) {
	at, err = call(ctx, f.readers[1], uint64(f.handle), uint64(i), uint64(f.block+16))
	if err == nil {
		ms, changed, err = f.word(4), rows{f.word(5), f.word(6)}, f.view.err
	}
	return at, ms, changed, err
}

func (f *source) close(ctx context.Context) (err error) {
	if f.handle != 0 {
		err = f.readers[2].CallWithStack(ctx, []uint64{uint64(f.handle)})
	}
	if err == nil && f.block != 0 {
		err = f.free.CallWithStack(ctx, []uint64{uint64(f.block)})
	}
	return err
}

// Rows of a frame, from the first one to before the second one
type rows [2]uint32

func (r rows) empty() bool { return r[1] <= r[0] }

// with returns the smallest range with both.
func (r rows) with(other rows) rows {
	switch {
	case r.empty():
		return other
	case other.empty():
		return r
	}
	return rows{min(r[0], other[0]), max(r[1], other[1])}
}

// moving is nativeMovie() of ../src/engine/sequence.mjs. After an error, nobody uses the instances again, so only then things may stay open.
func moving(ctx context.Context, from, to *instance, file []byte, kind Format, s settings) (result, error) {
	f := &source{instance: from, view: reader{memory: from.memory}}
	status, err := f.open(ctx, file, kind, s)
	out := result{status: status}
	if err == nil && status == statusSuccess {
		out, err = to.film(ctx, f, len(file), kind, s)
		if err == nil {
			err = to.movingFree.CallWithStack(ctx, nil)
		}
	}
	if err != nil {
		return result{}, err
	}
	return out, f.close(ctx)
}

// count returns the sides of an animation and how many frames it has. Their pixels aren't read.
func (m *instance) count(ctx context.Context, file []byte, kind Format, s settings) (result, error) {
	f := &source{instance: m, view: reader{memory: m.memory}}
	status, err := f.open(ctx, file, kind, s)
	out := result{status: status}
	if err == nil && status == statusSuccess {
		out.originalWidth, out.originalHeight, out.frames = int(f.word(0)), int(f.word(1)), int(f.word(2))
		err = f.view.err
	}
	if err != nil {
		return result{}, err
	}
	return out, f.close(ctx)
}

// frame is nativeFrame() of ../src/engine/sequence.mjs.
func (m *instance) frame(ctx context.Context, file []byte, kind Format, s settings) (result, error) {
	f := &source{instance: m, view: reader{memory: m.memory}}
	status, err := f.open(ctx, file, kind, s)
	out := result{status: status}
	if err == nil && status == statusSuccess {
		out, err = m.drawn(ctx, f, kind, s)
	}
	if err != nil {
		return result{}, err
	}
	return out, f.close(ctx)
}

func (m *instance) drawn(ctx context.Context, f *source, kind Format, s settings) (out result, err error) {
	width, height, across, down := int(f.word(0)), int(f.word(1)), f.word(4), f.word(5)
	var meaning []byte
	if kind != GIF {
		meaning = f.view.piece(f.word(8), f.word(9))
	}
	var at, status uint32
	for i, all := 0, int(f.word(2)); i < all && i <= s.frame; i++ {
		if at, status, _, err = f.next(ctx, i); err != nil || at == 0 {
			return result{status: status}, err
		}
	}
	// The memory can move when it grows, so this needs a copy.
	pixels := slices.Clone(f.view.piece(at, across*down*4))
	if f.view.err != nil {
		return out, f.view.err
	}
	if at, err = m.copyIn(ctx, pixels, meaning); err != nil || at == 0 {
		return result{status: statusLimit}, err
	}
	careful := uint64(0)
	if s.careful {
		careful = 1
	}
	// The module has cut off the rest already.
	if s.place != nil {
		s.place = &[2]int{65537, 65537}
	}
	boundW, boundH := s.bounds()
	// This frees the copy.
	at, err = call(ctx, m.convert, uint64(at), uint64(len(pixels)+len(meaning)), boundW, boundH, s.with(s.quality, 0, 0), uint64(s.target()|s.ways),
		uint64(across), uint64(down), 1, 0, careful)
	if err != nil {
		return out, err
	}
	out, err = m.collect(ctx, at, false)
	out.originalWidth, out.originalHeight = width, height
	return out, err
}

// film is encodeMovie() of ../src/engine/sequence.mjs. The caller frees what this leaves in the module.
func (m *instance) film(ctx context.Context, f *source, size int, kind Format, s settings) (result, error) {
	out := result{format: AVIF, originalWidth: int(f.word(0)), originalHeight: int(f.word(1)), frames: int(f.word(2)), width: int(f.word(4)), height: int(f.word(5))}
	plays := f.word(3)
	var meaning []byte
	// Nobody uses the color profiles of GIF files.
	if kind != GIF {
		meaning = f.view.piece(f.word(8), f.word(9))
	}
	if f.view.err != nil {
		return out, f.view.err
	}
	refused, opaque := result{status: statusLimit}, uint64(0)
	all := sums{out.frames, int(f.word(6)), int(f.word(7))}
	if s.instead != nil {
		opaque = 1
		if s.instead.format == WebP && staysWebP(kind, size, out.width*out.height*out.frames, all, s.room()) {
			return refused, nil
		}
	}
	at, err := call(ctx, m.movingStart, uint64(out.width), uint64(out.height), uint64(s.quality), uint64(movieWays(s.ways, all)), uint64(out.frames), uint64(plays),
		uint64(len(meaning)), opaque)
	if err != nil || at == 0 {
		return refused, err
	}
	if at, err = call(ctx, m.movingColors); err == nil {
		err = m.write(at, meaning)
	}
	var last rows
	for i, all := 0, out.frames; err == nil && i < all; i++ {
		at, ms, changed, err := f.next(ctx, i)
		if err != nil {
			return out, err
		}
		if at == 0 {
			return result{status: ms}, nil
		}
		// The frame before the last one is there, so its rows that have changed since then are missing.
		missing := rows{0, uint32(out.height)}
		if i > 1 && changed[1]-changed[0] < missing[1] {
			missing = changed.with(last)
		}
		if err = m.copyRows(ctx, f, at, uint32(out.width)*4, missing); err != nil {
			return out, err
		}
		if at, err = call(ctx, m.movingAdd, uint64(ms), uint64(changed[0]), uint64(changed[1])); err != nil || at == 0 {
			return refused, err
		}
		// The last frame got longer instead.
		if at == 2 {
			out.frames--
		}
		last = changed
	}
	if err == nil {
		at, err = call(ctx, m.movingFinish)
	}
	if err != nil || at == 0 {
		return refused, err
	}
	written := reader{memory: m.memory}
	out.data = written.join(at)
	return out, written.err
}

// copyRows copies pixels straight from the memory of one module into that of the other.
func (m *instance) copyRows(ctx context.Context, f *source, at, line uint32, r rows) error {
	to, err := call(ctx, m.movingPixels)
	if err != nil || r.empty() {
		return err
	}
	part := f.view.piece(at+r[0]*line, (r[1]-r[0])*line)
	if f.view.err != nil {
		return f.view.err
	}
	return m.write(to+r[0]*line, part)
}
