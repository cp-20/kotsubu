package kotsubu

import (
	"context"
	"os"
	"path/filepath"
	"strconv"
	"testing"
)

// BenchmarkConvert writes a photo and a screenshot as WebP, with at most 360 and at most 1000 pixels on each side.
// The time to compile the module isn't part of it. testdata/pictures/README.md says where the pictures are from.
func BenchmarkConvert(b *testing.B) {
	ctx := context.Background()
	e, err := New(ctx, Config{Concurrency: 1})
	if err != nil {
		b.Fatal(err)
	}
	defer e.Close()
	for _, name := range []string{"photo.jpg", "screenshot.png"} {
		src, err := os.ReadFile(filepath.Join("testdata", "pictures", name))
		if err != nil {
			b.Fatal(err)
		}
		for _, side := range []int{360, 1000} {
			b.Run(name+"/"+strconv.Itoa(side), func(b *testing.B) {
				for b.Loop() {
					if _, err := e.Convert(ctx, src, &Options{Width: side, Height: side, Quality: 80}); err != nil {
						b.Fatal(err)
					}
				}
			})
		}
	}
}
