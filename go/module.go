package kotsubu

import (
	"context"
	_ "embed"
	"fmt"
	"runtime"

	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/api"
	"github.com/tetratelabs/wazero/experimental"
)

// The C code of ../native, compiled without relaxed SIMD instructions, which wazero doesn't know.
var (
	//go:embed raster.wasm
	rasterCode []byte
	// Only the writer for AVIF files
	//go:embed avif.wasm
	avifCode []byte
)

// prepare turns a module into code for this computer, unless somebody has done that already.
func (e *Engine) prepare(ctx context.Context, m *module) error {
	m.compile.Do(func() {
		code := rasterCode
		if m == &e.avif {
			code = avifCode
		}
		m.code, m.err = e.runtime.CompileModule(experimental.WithCompilationWorkers(ctx, runtime.GOMAXPROCS(0)), code)
	})
	return m.err
}

// An instance has a memory of its own. Only one goroutine may use it at a time, and nobody after an error.
type instance struct {
	module    api.Module
	memory    api.Memory
	exhausted api.Function
	// Of raster
	malloc, free, convert, convertSVG, repack, below, freeOutput api.Function
	// Readers for animations: open, next and close
	gif, movie [3]api.Function
	// Of avif
	stillPixels, stillWrite, stillFree                                           api.Function
	movingStart, movingColors, movingPixels, movingAdd, movingFinish, movingFree api.Function
}

func instantiate(ctx context.Context, r wazero.Runtime, code wazero.CompiledModule) (*instance, error) {
	m, err := r.InstantiateModule(ctx, code, wazero.NewModuleConfig().WithName("").WithStartFunctions("_initialize"))
	if err != nil {
		return nil, err
	}
	readers := func(name string) (all [3]api.Function) {
		for i, step := range []string{"_open", "_next", "_close"} {
			all[i] = m.ExportedFunction(name + step)
		}
		return all
	}
	return &instance{
		module: m, memory: m.Memory(),
		exhausted:    m.ExportedFunction("exhausted"),
		malloc:       m.ExportedFunction("malloc"),
		free:         m.ExportedFunction("free"),
		convert:      m.ExportedFunction("proxy_convert"),
		convertSVG:   m.ExportedFunction("svg_convert"),
		repack:       m.ExportedFunction("proxy_repack"),
		below:        m.ExportedFunction("webp_below"),
		freeOutput:   m.ExportedFunction("free_output"),
		stillPixels:  m.ExportedFunction("still_pixels"),
		stillWrite:   m.ExportedFunction("still_write"),
		stillFree:    m.ExportedFunction("still_free"),
		gif:          readers("gif"),
		movie:        readers("movie"),
		movingStart:  m.ExportedFunction("moving_start"),
		movingColors: m.ExportedFunction("moving_colors"),
		movingPixels: m.ExportedFunction("moving_pixels"),
		movingAdd:    m.ExportedFunction("moving_add"),
		movingFinish: m.ExportedFunction("moving_finish"),
		movingFree:   m.ExportedFunction("moving_free"),
	}, nil
}

// A picture or a refusal, as the module returns it
type result struct {
	status                                               uint32
	data                                                 []byte
	width, height, frames, originalWidth, originalHeight int
	format                                               Format
	// The shorter version of an SVG file, and whether the source is as safe as that
	vector []byte
	safe   bool
	// If the data are pixels for an AVIF file
	raw *pixels
}

// pixels say what the data of a result are, if they aren't a file yet. ../native/avif-writer.h has the kinds of planes.
type pixels struct {
	planes uint32
	// What the colors mean: an ICC profile, or two numbers
	colors []byte
	// With an AVIF file of more bytes, a WebP file may be shorter, if this isn't 0.
	most uint32
}

// call runs a function that takes numbers and returns one.
func call(ctx context.Context, f api.Function, values ...uint64) (uint32, error) {
	if len(values) == 0 {
		values = make([]uint64, 1)
	}
	err := f.CallWithStack(ctx, values)
	return uint32(values[0]), err
}

// copyIn puts these parts into the memory of the module, one after the other. The address is 0 if there is no room.
func (m *instance) copyIn(ctx context.Context, parts ...[]byte) (uint32, error) {
	size := 0
	for _, part := range parts {
		size += len(part)
	}
	at, err := call(ctx, m.malloc, uint64(size))
	if err == nil && at != 0 {
		err = m.write(at, parts...)
	}
	return at, err
}

func (m *instance) write(at uint32, parts ...[]byte) error {
	for _, part := range parts {
		if !m.memory.Write(at, part) {
			return outside(at)
		}
		at += uint32(len(part))
	}
	return nil
}

func outside(at uint32) error { return fmt.Errorf("the address %#x is outside of the memory", at) }

// What to do with an SVG file. Its size is always known afterwards.
const (
	draw = 1 << iota
	clean
)

// run converts a file. The module frees the copy of it.
func (m *instance) run(ctx context.Context, file []byte, kind Format, s settings, needed int) (result, error) {
	if s.drawn {
		return m.frame(ctx, file, kind, s)
	}
	if kind == JPEG {
		file = file[jpegStart(file):]
	}
	at, err := m.copyIn(ctx, file)
	if err != nil {
		return result{}, err
	}
	if at == 0 {
		return result{status: statusLimit}, nil
	}
	target := uint64(s.target() | s.ways)
	width, height := s.bounds()
	if kind == SVG {
		at, err = call(ctx, m.convertSVG, uint64(at), uint64(len(file)), width, height,
			s.with(s.quality, 0, 0), target, uint64(needed))
	} else {
		careful := uint64(0)
		if s.careful {
			careful = 1
		}
		// The four numbers in front of the last one are only for pixels without a file.
		at, err = call(ctx, m.convert, uint64(at), uint64(len(file)), width, height,
			s.with(s.quality, 0, 0), target, 0, 0, 1, 0, careful)
	}
	if err != nil {
		return result{}, err
	}
	return m.collect(ctx, at, kind == SVG)
}

// pack writes the same numbers of a JPEG file again with shorter codes. See ../native/jpeg-repack.h.
func (m *instance) pack(ctx context.Context, file []byte, ways uint32) (result, error) {
	file = file[jpegStart(file):]
	at, err := m.copyIn(ctx, file)
	if err != nil {
		return result{}, err
	}
	if at == 0 {
		return result{status: statusLimit}, nil
	}
	// This frees the copy.
	if at, err = call(ctx, m.repack, uint64(at), uint64(len(file)), uint64(ways)); err != nil {
		return result{}, err
	}
	return m.collect(ctx, at, false)
}

// shorter writes a lossless WebP file of the pixels of an AVIF file with so many bytes. The result has no data if it's longer, or with the
// usual time much longer.
func (m *instance) shorter(ctx context.Context, raw result, s settings, size int) (result, error) {
	at, err := m.copyIn(ctx, raw.data, raw.raw.colors)
	if err != nil {
		return result{}, err
	}
	if at == 0 {
		return result{status: statusLimit}, nil
	}
	// This frees the copy.
	at, err = call(ctx, m.below, uint64(at), uint64(len(raw.data)+len(raw.raw.colors)), uint64(raw.width), uint64(raw.height),
		s.with(s.quality, raw.width, raw.height), uint64(s.ways), uint64(size))
	if err != nil {
		return result{}, err
	}
	return m.collect(ctx, at, false)
}

// still writes an AVIF file. See ../native/complete/avif-still.c.
func (m *instance) still(ctx context.Context, raw result, quality int, s settings) (result, error) {
	at, err := call(ctx, m.stillPixels, uint64(raw.width), uint64(raw.height), uint64(raw.raw.planes), uint64(len(raw.raw.colors)))
	if err != nil {
		return result{}, err
	}
	if at == 0 {
		return result{status: statusLimit}, nil
	}
	if err = m.write(at, raw.data, raw.raw.colors); err != nil {
		return result{}, err
	}
	if at, err = call(ctx, m.stillWrite, s.with(quality, raw.width, raw.height), uint64(s.ways)); err != nil {
		return result{}, err
	}
	out := result{status: statusLimit}
	if at != 0 {
		r := reader{memory: m.memory}
		out = raw
		out.format, out.data, out.raw = AVIF, r.join(at), nil
		if r.err != nil {
			return result{}, r.err
		}
	}
	return out, m.stillFree.CallWithStack(ctx, nil)
}

// collect copies a result, and lets the module free it.
func (m *instance) collect(ctx context.Context, at uint32, vector bool) (result, error) {
	out, err := m.read(at, vector)
	if err != nil {
		return result{}, err
	}
	return out, m.freeOutput.CallWithStack(ctx, nil)
}

// The formats of the results, by their numbers in the module. The last two are pixels for an AVIF file.
var formats = []Format{WebP, PNG, JPEG, JPEG, AVIF, AVIF}

// target returns the number of a format in the module. SVG has none, because nothing is drawn for it.
func (s *settings) target() uint32 {
	switch s.format {
	case PNG:
		return 1
	case JPEG:
		return 2
	case BaselineJPEG:
		return 3
	case AVIF:
		// Exact pixels can't come from planes.
		if s.quality == 100 {
			return 4
		}
		return 5
	case either:
		return 6
	case simple:
		return 7
	}
	return 0
}

// A reader looks at the memory of a module, and keeps the first error.
type reader struct {
	memory api.Memory
	err    error
}

func (r *reader) word(at uint32) uint32 {
	n, ok := r.memory.ReadUint32Le(at)
	if !ok && r.err == nil {
		r.err = outside(at)
	}
	return n
}

func (r *reader) piece(at, size uint32) []byte {
	part, ok := r.memory.Read(at, size)
	if !ok && r.err == nil {
		r.err = outside(at)
	}
	return part
}

// join copies the pieces of an Output, see ../native/output.h.
func (r *reader) join(at uint32) []byte {
	size := r.word(at + 8)
	if size > r.memory.Size() {
		r.err = outside(size)
		return nil
	}
	data := make([]byte, 0, size)
	for p := r.word(at); p != 0 && r.err == nil; p = r.word(p) {
		data = append(data, r.piece(r.word(p+4), r.word(p+8))...)
	}
	return data
}

// read copies the Result of ../native/codec.h: a few numbers, and a list with the pieces of the file.
func (m *instance) read(at uint32, vector bool) (out result, err error) {
	r := reader{memory: m.memory}
	out.status = r.word(at)
	if out.status == statusFormat && r.word(at+48)&2 != 0 {
		out.status = statusHTML
		// Only the source has the text, if it's harmless.
		out.safe = r.word(at+48)&1 != 0
	}
	if out.status == statusSuccess {
		out.width, out.height = int(r.word(at+4)), int(r.word(at+8))
		out.originalWidth, out.originalHeight = int(r.word(at+12)), int(r.word(at+16))
		out.frames = int(r.word(at + 20))
		if n := r.word(at + 64); n < uint32(len(formats)) {
			out.format = formats[n]
		}
		out.data = r.join(at + 28)
		if out.format == AVIF {
			out.raw = &pixels{planes: r.word(at+24) >> 1, most: r.word(at + 60)}
			if size := r.word(at + 56); size != 0 {
				out.raw.colors = append([]byte{}, r.piece(r.word(at+52), size)...)
			}
		}
	}
	if vector {
		if start := r.word(at + 40); start != 0 {
			out.vector = append([]byte{}, r.piece(start, r.word(at+44))...)
			out.safe = r.word(at+48) != 0
		}
	}
	return out, r.err
}
