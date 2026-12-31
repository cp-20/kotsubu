package kotsubu

import (
	"context"
	"os"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
)

// The memory must not grow with the number of conversions, damaged files and refusals included. KOTSUBU_COUNT is that number.
func TestMemoryStays(t *testing.T) {
	count, _ := strconv.Atoi(os.Getenv("KOTSUBU_COUNT"))
	count = max(count, 2000)
	e := testEngine(t)
	whole := pngOf(noisy(120, 80))
	moving := film(90, 60, 4)
	files := [][]byte{whole, jpegOf(noisy(160, 100)), whole[:len(whole)/2], moving, moving[:len(moving)*2/3],
		[]byte(`<svg xmlns="http://www.w3.org/2000/svg" width="90" height="60"><circle cx="40" cy="30" r="20" fill="#38d"/></svg>`)}
	used := func() uint64 {
		runtime.GC()
		var m runtime.MemStats
		runtime.ReadMemStats(&m)
		return m.HeapAlloc
	}
	convert := func(count int) {
		var next atomic.Int64
		var all sync.WaitGroup
		for range runtime.GOMAXPROCS(0) {
			all.Add(1)
			go func() {
				defer all.Done()
				for i := int(next.Add(1)); i <= count; i = int(next.Add(1)) {
					e.Convert(context.Background(), files[i%len(files)], &Options{Width: 1 + i%90, Format: []Format{WebP, PNG, JPEG, AVIF}[i/len(files)%4]})
				}
			}()
		}
		all.Wait()
	}
	convert(count / 4)
	before := used()
	convert(count)
	after := used()
	t.Logf("%d conversions: %d KiB before, %d KiB after", count, before>>10, after>>10)
	// The memory of an instance can still grow once.
	if after > before+8<<20 {
		t.Errorf("%d conversions left %d KiB", count, (after-before)>>10)
	}
}
