package kotsubu

import (
	"context"
	"errors"
	"math/bits"
	"runtime"
	"slices"
	"sync"
	"time"

	"github.com/tetratelabs/wazero"
)

// Config sets up an Engine. The zero value is what the functions of this package use.
type Config struct {
	// Concurrency is how many conversions run at the same time. All others wait for their turn.
	// The default is runtime.GOMAXPROCS(0). Each of them needs up to 64 MiB of memory, also for half a minute after its end, and as much
	// again if it writes AVIF files.
	Concurrency int
	// CacheDir is a folder for the compiled code, so that only the first process on this computer has to compile it.
	// Nobody else should be able to write there. The default is no folder.
	CacheDir string
	// Interruptible lets the end of a context stop a conversion that has already begun. For that, the code looks for it in every loop, so
	// all conversions of this engine take two to four times as long. Without it, a context only ends the time in which a call waits.
	Interruptible bool
}

// An Engine converts pictures. Many goroutines can use it at the same time. Most programs don't need one of their own:
// the functions of this package share one, which begins with the first call.
type Engine struct {
	runtime wazero.Runtime
	cache   wazero.CompilationCache
	// raster does everything but writing AVIF files. Most programs only need this one.
	raster, avif module
	// Whoever has put something in here may run a conversion.
	turns         chan struct{}
	interruptible bool
	closing       sync.Once
	failure       error // of Close

	mu     sync.Mutex
	clean  *time.Timer // calls trim, or nil if nothing is idle
	closed bool
}

// A module has some instances that rest. The mutex of the engine is also for them.
type module struct {
	compile sync.Once
	code    wazero.CompiledModule
	err     error
	idle    []idleInstance // the one that rests for the shortest time is the last one
}

type idleInstance struct {
	*instance
	since time.Time
}

// ErrClosed is the error of all calls after Close.
var ErrClosed = errors.New("kotsubu: the engine is closed")

// New compiles the code of an Engine. This takes about half a second of CPU time, unless Config.CacheDir has
// the code already. The code that writes AVIF files is only compiled for the first of them, in about a tenth of that time.
//
// It fails on processors with 32 bits, where wazero gives wrong results.
func New(ctx context.Context, config Config) (*Engine, error) {
	return newEngine(ctx, config, wazero.NewRuntimeConfig())
}

func newEngine(ctx context.Context, config Config, settings wazero.RuntimeConfig) (*Engine, error) {
	// Its interpreter takes the sign of a number with 64 bits from an int, for i64x2.bitmask. This made damaged JPEG files.
	if bits.UintSize < 64 {
		return nil, errors.New("kotsubu: this package needs a processor with 64 bits")
	}
	if config.Concurrency < 0 {
		return nil, invalid("Concurrency can't be negative.")
	}
	if config.Concurrency == 0 {
		config.Concurrency = runtime.GOMAXPROCS(0)
	}
	e := &Engine{turns: make(chan struct{}, config.Concurrency), interruptible: config.Interruptible}
	settings = settings.WithCloseOnContextDone(config.Interruptible)
	if config.CacheDir != "" {
		cache, err := wazero.NewCompilationCacheWithDir(config.CacheDir)
		if err != nil {
			return nil, err
		}
		e.cache = cache
		settings = settings.WithCompilationCache(cache)
	}
	e.runtime = wazero.NewRuntimeWithConfig(ctx, settings)
	if err := e.prepare(ctx, &e.raster); err != nil {
		e.runtime.Close(ctx)
		if e.cache != nil {
			e.cache.Close(ctx)
		}
		return nil, err
	}
	return e, nil
}

// Close waits for the conversions that run, and frees all memory. If somebody else has called it already, it waits for the same.
func (e *Engine) Close() error {
	e.closing.Do(func() { e.failure = e.close() })
	return e.failure
}

func (e *Engine) close() error {
	e.mu.Lock()
	e.closed = true
	e.mu.Unlock()
	for range cap(e.turns) {
		e.turns <- struct{}{}
	}
	// Those who still wait for a turn get it, and see that the engine is closed.
	for range cap(e.turns) {
		<-e.turns
	}
	e.mu.Lock()
	if e.clean != nil {
		e.clean.Stop()
	}
	e.raster.idle, e.avif.idle = nil, nil
	e.mu.Unlock()
	ctx := context.Background()
	err := e.runtime.Close(ctx)
	if e.cache != nil {
		err = errors.Join(err, e.cache.Close(ctx))
	}
	return err
}

// How long an instance waits for another conversion. Memory of WebAssembly never shrinks, so this is how a program gets it back
// after many conversions at the same time, or large ones. A new instance costs some milliseconds.
const longestRest = 30 * time.Second

func (e *Engine) put(from *module, m *instance) {
	e.mu.Lock()
	defer e.mu.Unlock()
	from.idle = append(from.idle, idleInstance{m, time.Now()})
	if e.clean == nil {
		e.clean = time.AfterFunc(longestRest, e.trim)
	}
}

// trim closes the instances that nobody has needed for a while.
func (e *Engine) trim() {
	e.mu.Lock()
	defer e.mu.Unlock()
	if e.closed {
		return
	}
	next := time.Duration(-1)
	for _, from := range []*module{&e.raster, &e.avif} {
		n := 0
		for n < len(from.idle) && time.Since(from.idle[n].since) >= longestRest {
			from.idle[n].module.Close(context.Background())
			n++
		}
		from.idle = slices.Delete(from.idle, 0, n)
		if len(from.idle) > 0 {
			if rest := longestRest - time.Since(from.idle[0].since); next < 0 || rest < next {
				next = max(rest, 0)
			}
		}
	}
	if next < 0 {
		e.clean = nil
		return
	}
	e.clean.Reset(next)
}

func (e *Engine) take(ctx context.Context, from *module) (*instance, error) {
	e.mu.Lock()
	if e.closed {
		e.mu.Unlock()
		return nil, ErrClosed
	}
	if n := len(from.idle); n > 0 {
		m := from.idle[n-1].instance
		from.idle = slices.Delete(from.idle, n-1, n)
		e.mu.Unlock()
		return m, nil
	}
	e.mu.Unlock()
	err := e.prepare(ctx, from)
	var m *instance
	if err == nil {
		m, err = instantiate(ctx, e.runtime, from.code)
	}
	if err != nil {
		return nil, statusError(statusCodec, err)
	}
	return m, nil
}

// do runs one step of a conversion with an instance of raster or avif. The second result tells whether that needed more memory than it can have.
func (e *Engine) do(ctx context.Context, from *module, step func(context.Context, *instance) (result, error)) (out result, refused bool, err error) {
	refused, err = e.turn(ctx, func() (bool, error) {
		var full bool
		var err error
		out, full, err = e.step(ctx, from, step)
		return full, err
	})
	return
}

// turn waits until fewer conversions run than there may be.
func (e *Engine) turn(ctx context.Context, work func() (bool, error)) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	select {
	case e.turns <- struct{}{}:
	case <-ctx.Done():
		return false, ctx.Err()
	}
	defer func() { <-e.turns }()
	return work()
}

// step is do without waiting. A step can have another one inside, with an instance of the other module.
func (e *Engine) step(ctx context.Context, from *module, step func(context.Context, *instance) (result, error)) (out result, refused bool, err error) {
	always := context.WithoutCancel(ctx)
	m, err := e.take(always, from)
	if err != nil {
		return out, false, err
	}
	if !e.interruptible {
		ctx = always
	}
	out, err = step(ctx, m)
	if ctx.Err() != nil {
		// wazero closes the instance, but maybe only a moment after the last function.
		m.module.Close(always)
		if err != nil {
			return result{}, false, ctx.Err()
		}
		return out, false, nil
	}
	n, failure := call(always, m.exhausted)
	if err = errors.Join(err, failure); err == nil && n == 0 {
		e.put(from, m)
		return out, false, nil
	}
	// Nobody uses an instance again after an error, or when it once had too little memory.
	m.module.Close(always)
	if err != nil {
		return result{status: statusCodec}, n != 0, statusError(statusCodec, err)
	}
	return out, true, nil
}
