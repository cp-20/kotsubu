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
	// The default is runtime.GOMAXPROCS(0). Each of them needs up to 64 MiB of memory, also for half a minute after its end.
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
	code    wazero.CompiledModule
	cache   wazero.CompilationCache
	// Whoever has put something in here may run a conversion.
	turns         chan struct{}
	interruptible bool
	closing       sync.Once
	failure       error // of Close

	mu     sync.Mutex
	idle   []idleInstance // the one that rests for the shortest time is the last one
	clean  *time.Timer    // calls trim, or nil if nothing is idle
	closed bool
}

type idleInstance struct {
	*instance
	since time.Time
}

// ErrClosed is the error of all calls after Close.
var ErrClosed = errors.New("kotsubu: the engine is closed")

// New compiles the code of an Engine. This takes about half a second of CPU time, unless Config.CacheDir has
// the code already.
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
	var err error
	if e.runtime, e.code, err = compile(ctx, settings); err != nil {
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
	e.idle = nil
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

func (e *Engine) put(m *instance) {
	e.mu.Lock()
	defer e.mu.Unlock()
	e.idle = append(e.idle, idleInstance{m, time.Now()})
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
	n := 0
	for n < len(e.idle) && time.Since(e.idle[n].since) >= longestRest {
		e.idle[n].module.Close(context.Background())
		n++
	}
	e.idle = slices.Delete(e.idle, 0, n)
	if len(e.idle) == 0 {
		e.clean = nil
		return
	}
	e.clean.Reset(longestRest - time.Since(e.idle[0].since))
}

func (e *Engine) take(ctx context.Context) (*instance, error) {
	e.mu.Lock()
	if e.closed {
		e.mu.Unlock()
		return nil, ErrClosed
	}
	if n := len(e.idle); n > 0 {
		m := e.idle[n-1].instance
		e.idle = slices.Delete(e.idle, n-1, n)
		e.mu.Unlock()
		return m, nil
	}
	e.mu.Unlock()
	m, err := instantiate(ctx, e.runtime, e.code)
	if err != nil {
		return nil, statusError(statusCodec, err)
	}
	return m, nil
}

// do runs one step of a conversion. The second result tells whether the module needed more memory than it can have.
func (e *Engine) do(ctx context.Context, step func(context.Context, *instance) (result, error)) (out result, refused bool, err error) {
	if err = ctx.Err(); err != nil {
		return
	}
	select {
	case e.turns <- struct{}{}:
	case <-ctx.Done():
		return out, false, ctx.Err()
	}
	defer func() { <-e.turns }()
	always := context.WithoutCancel(ctx)
	m, err := e.take(always)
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
		e.put(m)
		return out, false, nil
	}
	// Nobody uses an instance again after an error, or when it once had too little memory.
	m.module.Close(always)
	if err != nil {
		return result{status: statusCodec}, n != 0, statusError(statusCodec, err)
	}
	return out, true, nil
}
