// times ROUNDS SIDE FILE...: how long conversions to WebP take. The first line has the milliseconds to compile the module, those of the first
// conversion, and those with a folder that has the compiled code. Then the median of the last two thirds of the rounds for each file.
package main

import (
	"context"
	"fmt"
	"os"
	"slices"
	"strconv"
	"time"

	kotsubu "github.com/cp-20/kotsubu/go"
)

func must[T any](v T, err error) T {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	return v
}

func since(start time.Time) float64 { return float64(time.Since(start).Microseconds()) / 1000 }

func main() {
	ctx := context.Background()
	rounds, side := must(strconv.Atoi(os.Args[1])), must(strconv.Atoi(os.Args[2]))
	options := &kotsubu.Options{Width: side, Height: side, Quality: 80}
	var files [][]byte
	for _, name := range os.Args[3:] {
		files = append(files, must(os.ReadFile(name)))
	}
	start := time.Now()
	e := must(kotsubu.New(ctx, kotsubu.Config{Concurrency: 1}))
	compile := since(start)
	start = time.Now()
	must(e.Convert(ctx, files[0], options))
	first := since(start)
	folder := must(os.MkdirTemp("", "kotsubu"))
	defer os.RemoveAll(folder)
	var cached float64
	for range 2 {
		start = time.Now()
		other := must(kotsubu.New(ctx, kotsubu.Config{CacheDir: folder}))
		cached = since(start)
		other.Close()
	}
	fmt.Printf("compile %.0f ms, first conversion %.1f ms, with a cache %.1f ms\n", compile, first, cached)
	times := make([][]float64, len(files))
	sizes := make([]int, len(files))
	for range rounds {
		for i, file := range files {
			start := time.Now()
			out := must(e.Convert(ctx, file, options))
			times[i] = append(times[i], since(start))
			sizes[i] = len(out.Data)
		}
	}
	for i, t := range times {
		t = t[len(t)/3:]
		slices.Sort(t)
		fmt.Printf("%.2f ms\t%d bytes\t%s\n", t[len(t)/2], sizes[i], os.Args[3+i])
	}
}
