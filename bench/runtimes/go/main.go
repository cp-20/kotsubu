// host - JOBS ROUNDS SKIPPED OUT.json: the same conversions with the Go package of this repository
package main

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"hash/fnv"
	"os"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"time"

	kotsubu "github.com/cp-20/kotsubu/go"
)

type job struct {
	Name    string  `json:"name"`
	Status  int     `json:"status"`
	Width   int     `json:"width"`
	Height  int     `json:"height"`
	Frames  int     `json:"frames"`
	Size    int     `json:"size"`
	Hash    string  `json:"hash"`
	First   float64 `json:"first"`
	Ms      float64 `json:"ms"`
	Least   float64 `json:"least"`
	input   []byte
	options kotsubu.Options
	times   []float64
}

func must[T any](v T, err error) T {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	return v
}

func ms(t time.Time) float64 { return float64(time.Since(t).Nanoseconds()) / 1e6 }

func main() {
	ctx, args := context.Background(), os.Args[1:]
	rounds, skipped := must(strconv.Atoi(args[2])), must(strconv.Atoi(args[3]))
	var jobs []*job
	input := 0
	lines := bufio.NewScanner(must(os.Open(args[1])))
	for lines.Scan() {
		f := strings.Split(lines.Text(), "\t")
		n := make([]int, 4)
		for i := range n {
			n[i] = must(strconv.Atoi(f[3+i]))
		}
		j := &job{Name: f[0], input: must(os.ReadFile(f[1])), options: kotsubu.Options{Width: n[0], Height: n[1], Quality: n[2],
			Format: []kotsubu.Format{kotsubu.WebP, kotsubu.PNG, kotsubu.JPEG}[n[3]]}}
		input += len(j.input)
		jobs = append(jobs, j)
	}
	t := time.Now()
	e := must(kotsubu.New(ctx, kotsubu.Config{Concurrency: 1}))
	compile := ms(t)
	for round := range rounds {
		for _, j := range jobs {
			if j.Status != 0 {
				continue
			}
			start := time.Now()
			o, err := e.Convert(ctx, j.input, &j.options)
			took := ms(start)
			if round == 0 {
				j.First = took
				if err != nil {
					j.Status = 1
				} else {
					j.Width, j.Height, j.Frames, j.Size = o.Width, o.Height, o.Frames, len(o.Data)
					sum := fnv.New64a()
					sum.Write(o.Data)
					j.Hash = fmt.Sprintf("%016x", sum.Sum64())
				}
			}
			if round >= skipped {
				j.times = append(j.times, took)
			}
		}
	}
	for _, j := range jobs {
		if len(j.times) > 0 {
			slices.Sort(j.times)
			j.Ms, j.Least = j.times[len(j.times)/2], j.times[0]
		}
	}
	high := 0.0
	for _, line := range strings.Split(string(must(os.ReadFile("/proc/self/status"))), "\n") {
		if strings.HasPrefix(line, "VmHWM:") {
			high = must(strconv.ParseFloat(strings.Fields(line)[1], 64)) / 1024
		}
	}
	// Again with a folder that has the compiled code already. This comes last, because it needs memory, too.
	folder := must(os.MkdirTemp("", "kotsubu"))
	defer os.RemoveAll(folder)
	cached := 0.0
	for range 2 {
		t = time.Now()
		other := must(kotsubu.New(ctx, kotsubu.Config{Concurrency: 1, CacheDir: folder}))
		cached = ms(t)
		other.Close()
	}
	version := ""
	for _, d := range must(info()).Deps {
		if d.Path == "github.com/tetratelabs/wazero" {
			version = d.Version
		}
	}
	result := must(json.Marshal(map[string]any{"runtime": "Kotsubu for Go with wazero " + version, "compile": compile, "cached": cached, "high": high, "input": float64(input) / (1 << 20), "jobs": jobs}))
	if err := os.WriteFile(args[4], result, 0o644); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func info() (*debug.BuildInfo, error) {
	b, ok := debug.ReadBuildInfo()
	if !ok {
		return nil, fmt.Errorf("no information about the build")
	}
	return b, nil
}
