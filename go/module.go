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
//
//go:embed raster.wasm
var wasm []byte

// compile turns the module into code for this computer.
func compile(ctx context.Context, config wazero.RuntimeConfig) (wazero.Runtime, wazero.CompiledModule, error) {
	ctx = experimental.WithCompilationWorkers(ctx, runtime.GOMAXPROCS(0))
	r := wazero.NewRuntimeWithConfig(ctx, config)
	code, err := r.CompileModule(ctx, wasm)
	if err != nil {
		r.Close(ctx)
		return nil, nil, err
	}
	return r, code, nil
}

// An instance has a memory of its own. Only one goroutine may use it at a time, and nobody after an error.
type instance struct {
	module                                                     api.Module
	memory                                                     api.Memory
	malloc, convert, convertSVG, repack, freeOutput, exhausted api.Function
}

func instantiate(ctx context.Context, r wazero.Runtime, code wazero.CompiledModule) (*instance, error) {
	m, err := r.InstantiateModule(ctx, code, wazero.NewModuleConfig().WithName("").WithStartFunctions("_initialize"))
	if err != nil {
		return nil, err
	}
	return &instance{
		module: m, memory: m.Memory(),
		malloc:     m.ExportedFunction("malloc"),
		convert:    m.ExportedFunction("proxy_convert"),
		convertSVG: m.ExportedFunction("svg_convert"),
		repack:     m.ExportedFunction("proxy_repack"),
		freeOutput: m.ExportedFunction("free_output"),
		exhausted:  m.ExportedFunction("exhausted"),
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
}

// call runs a function that takes numbers and returns one.
func call(ctx context.Context, f api.Function, values ...uint64) (uint32, error) {
	if len(values) == 0 {
		values = make([]uint64, 1)
	}
	err := f.CallWithStack(ctx, values)
	return uint32(values[0]), err
}

// copyIn puts a file into the memory of the module. The address is 0 if there is no room.
func (m *instance) copyIn(ctx context.Context, file []byte) (uint32, error) {
	at, err := call(ctx, m.malloc, uint64(len(file)))
	if err == nil && at != 0 && !m.memory.Write(at, file) {
		err = outside(at)
	}
	return at, err
}

func outside(at uint32) error { return fmt.Errorf("the address %#x is outside of the memory", at) }

// What to do with an SVG file. Its size is always known afterwards.
const (
	draw = 1 << iota
	clean
)

// run converts a file. The module frees the copy of it.
func (m *instance) run(ctx context.Context, file []byte, kind Format, s settings, needed int) (result, error) {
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
	target := uint64(target(s.format) | s.ways)
	if kind == SVG {
		at, err = call(ctx, m.convertSVG, uint64(at), uint64(len(file)), uint64(s.width), uint64(s.height),
			uint64(s.quality), target, uint64(needed))
	} else {
		careful := uint64(0)
		if s.careful {
			careful = 1
		}
		// The four numbers in front of the last one are only for pixels without a file.
		at, err = call(ctx, m.convert, uint64(at), uint64(len(file)), uint64(s.width), uint64(s.height),
			uint64(s.quality), target, 0, 0, 1, 0, careful)
	}
	if err != nil {
		return result{}, err
	}
	return m.collect(ctx, at, kind == SVG)
}

// pack writes the same numbers of a JPEG file again with shorter codes. See ../native/jpeg-repack.h.
func (m *instance) pack(ctx context.Context, file []byte, effort uint32) (result, error) {
	file = file[jpegStart(file):]
	at, err := m.copyIn(ctx, file)
	if err != nil {
		return result{}, err
	}
	if at == 0 {
		return result{status: statusLimit}, nil
	}
	// This frees the copy.
	if at, err = call(ctx, m.repack, uint64(at), uint64(len(file)), uint64(effort)); err != nil {
		return result{}, err
	}
	return m.collect(ctx, at, false)
}

// collect copies a result, and lets the module free it.
func (m *instance) collect(ctx context.Context, at uint32, vector bool) (result, error) {
	out, err := m.read(at, vector)
	if err != nil {
		return result{}, err
	}
	return out, m.freeOutput.CallWithStack(ctx, nil)
}

// The formats of the results, by their numbers in the module
var formats = []Format{WebP, PNG, JPEG, JPEG}

// target returns the number of a format in the module. SVG has none, because nothing is drawn for it.
func target(format Format) uint32 {
	switch format {
	case PNG:
		return 1
	case JPEG:
		return 2
	case BaselineJPEG:
		return 3
	case simple:
		return 7
	}
	return 0
}

// read copies the Result of ../native/codec.h: a few numbers, and a list with the pieces of the file.
func (m *instance) read(at uint32, vector bool) (out result, err error) {
	word := func(at uint32) uint32 {
		n, ok := m.memory.ReadUint32Le(at)
		if !ok && err == nil {
			err = outside(at)
		}
		return n
	}
	piece := func(at, size uint32) []byte {
		part, ok := m.memory.Read(at, size)
		if !ok && err == nil {
			err = outside(at)
		}
		return part
	}
	out.status = word(at)
	if out.status == statusSuccess {
		out.width, out.height = int(word(at+4)), int(word(at+8))
		out.originalWidth, out.originalHeight = int(word(at+12)), int(word(at+16))
		out.frames = int(word(at + 20))
		if n := word(at + 64); n < uint32(len(formats)) {
			out.format = formats[n]
		}
		size := word(at + 36)
		if size > m.memory.Size() {
			return out, outside(size)
		}
		out.data = make([]byte, 0, size)
		for p := word(at + 28); p != 0 && err == nil; p = word(p) {
			out.data = append(out.data, piece(word(p+4), word(p+8))...)
		}
	}
	if vector {
		if start := word(at + 40); start != 0 {
			out.vector = append([]byte{}, piece(start, word(at+44))...)
			out.safe = word(at+48) != 0
		}
	}
	return out, err
}
