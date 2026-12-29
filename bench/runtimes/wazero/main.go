// host MODULE JOBS ROUNDS SKIPPED OUT.json [interpreter]: Kotsubu's module in wazero. It does the same as engine.mjs.
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"hash/fnv"
	"os"
	"runtime/debug"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/tetratelabs/wazero"
	"github.com/tetratelabs/wazero/api"
)

type job struct {
	Name   string  `json:"name"`
	Status uint32  `json:"status"`
	Width  uint32  `json:"width"`
	Height uint32  `json:"height"`
	Frames uint32  `json:"frames"`
	Size   int     `json:"size"`
	Hash   string  `json:"hash"`
	First  float64 `json:"first"`
	Ms     float64 `json:"ms"`
	Least  float64 `json:"least"`
	input  []byte
	svg    bool
	rest   [4]uint64
	times  []float64
}

type image struct {
	status, width, height, frames uint32
	data                          []byte
}

// An instance of the module, for one goroutine at a time
type converter struct {
	module                           api.Module
	memory                           api.Memory
	malloc, convert, svg, freeOutput api.Function
}

func must[T any](v T, err error) T {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	return v
}

func ms(t time.Time) float64 { return float64(time.Since(t).Nanoseconds()) / 1e6 }

func open(ctx context.Context, r wazero.Runtime, code wazero.CompiledModule) *converter {
	m := must(r.InstantiateModule(ctx, code, wazero.NewModuleConfig().WithName("").WithStartFunctions("_initialize")))
	return &converter{m, m.Memory(), m.ExportedFunction("malloc"), m.ExportedFunction("proxy_convert"), m.ExportedFunction("svg_convert"), m.ExportedFunction("free_output")}
}

func (c *converter) word(at uint32) uint32 {
	n, ok := c.memory.ReadUint32Le(at)
	if !ok {
		panic("outside of the memory")
	}
	return n
}

func (c *converter) run(ctx context.Context, j *job) image {
	var stack [11]uint64
	n := uint64(len(j.input))
	stack[0] = n
	if err := c.malloc.CallWithStack(ctx, stack[:1]); err != nil {
		panic(err)
	}
	at := uint32(stack[0])
	if at == 0 {
		return image{status: 413}
	}
	if !c.memory.Write(at, j.input) {
		panic("outside of the memory")
	}
	// The module frees the input.
	var err error
	if j.svg {
		stack = [11]uint64{uint64(at), n, j.rest[0], j.rest[1], j.rest[2], j.rest[3], 1}
		err = c.svg.CallWithStack(ctx, stack[:7])
	} else {
		stack = [11]uint64{uint64(at), n, j.rest[0], j.rest[1], j.rest[2], j.rest[3], 0, 0, 1, 0, 0}
		err = c.convert.CallWithStack(ctx, stack[:])
	}
	if err != nil {
		panic(err)
	}
	r := uint32(stack[0])
	out := image{status: c.word(r), width: c.word(r + 4), height: c.word(r + 8), frames: c.word(r + 20)}
	if out.status == 0 {
		out.data = make([]byte, 0, c.word(r+36))
		for piece := c.word(r + 28); piece != 0; piece = c.word(piece) {
			part, ok := c.memory.Read(c.word(piece+4), c.word(piece+8))
			if !ok {
				panic("outside of the memory")
			}
			out.data = append(out.data, part...)
		}
	}
	if err := c.freeOutput.CallWithStack(ctx, stack[:1]); err != nil {
		panic(err)
	}
	return out
}

func main() {
	ctx, args := context.Background(), os.Args[1:]
	binary, rounds, skipped := must(os.ReadFile(args[0])), must(strconv.Atoi(args[2])), must(strconv.Atoi(args[3]))
	config := func() wazero.RuntimeConfig {
		if len(args) > 5 && args[5] == "interpreter" {
			return wazero.NewRuntimeConfigInterpreter()
		}
		return wazero.NewRuntimeConfigCompiler()
	}
	var jobs []*job
	input := 0
	lines := bufio.NewScanner(must(os.Open(args[1])))
	for lines.Scan() {
		f := strings.Split(lines.Text(), "\t")
		j := &job{Name: f[0], input: must(os.ReadFile(f[1])), svg: f[2] == "1"}
		for i := range j.rest {
			j.rest[i] = must(strconv.ParseUint(f[3+i], 10, 32))
		}
		input += len(j.input)
		jobs = append(jobs, j)
	}
	t := time.Now()
	r := wazero.NewRuntimeWithConfig(ctx, config())
	code := must(r.CompileModule(ctx, binary))
	compile := ms(t)
	t = time.Now()
	c := open(ctx, r, code)
	instance, instances := ms(t), 1
	for round := 0; round < rounds; round++ {
		for _, j := range jobs {
			if j.Status != 0 {
				continue
			}
			start := time.Now()
			o := c.run(ctx, j)
			took := ms(start)
			if round == 0 {
				j.Status, j.Width, j.Height, j.Frames, j.Size, j.First = o.status, o.width, o.height, o.frames, len(o.data), took
				if o.data != nil {
					sum := fnv.New64a()
					sum.Write(o.data)
					j.Hash = fmt.Sprintf("%016x", sum.Sum64())
				}
			}
			if round >= skipped {
				j.times = append(j.times, took)
			}
			// As in the package, nobody uses an instance again after it has run out of memory. The later rounds leave this picture out.
			if o.status != 0 {
				c.module.Close(ctx)
				c = open(ctx, r, code)
				instances++
			}
		}
	}
	for _, j := range jobs {
		if len(j.times) > 0 {
			sort.Float64s(j.times)
			j.Ms, j.Least = j.times[len(j.times)/2], j.times[0]
		}
	}
	high := 0.0
	for _, line := range strings.Split(string(must(os.ReadFile("/proc/self/status"))), "\n") {
		if strings.HasPrefix(line, "VmHWM:") {
			high = must(strconv.ParseFloat(strings.Fields(line)[1], 64)) / 1024
		}
	}
	// Compiling again with a folder that has the compiled code already. This comes last, because it needs memory, too.
	folder := must(os.MkdirTemp("", "wazero"))
	defer os.RemoveAll(folder)
	cached := 0.0
	for i := 0; i < 2; i++ {
		cache := must(wazero.NewCompilationCacheWithDir(folder))
		t = time.Now()
		other := wazero.NewRuntimeWithConfig(ctx, config().WithCompilationCache(cache))
		must(other.CompileModule(ctx, binary))
		cached = ms(t)
		other.Close(ctx)
		cache.Close(ctx)
	}
	version := "?"
	if info, ok := debug.ReadBuildInfo(); ok {
		for _, d := range info.Deps {
			if d.Path == "github.com/tetratelabs/wazero" {
				version = d.Version + ", " + info.GoVersion
			}
		}
	}
	if len(args) > 5 {
		version += ", " + args[5]
	}
	result := must(json.Marshal(map[string]any{"runtime": "wazero " + version, "module": args[0], "compile": compile, "cached": cached, "instance": instance, "instances": instances,
		"memory": float64(c.memory.Size()) / (1 << 20), "high": high, "input": float64(input) / (1 << 20), "jobs": jobs}))
	if err := os.WriteFile(args[4], result, 0o644); err != nil {
		panic(err)
	}
	fmt.Println("wazero", version, "compile", compile, "cached", cached)
}
