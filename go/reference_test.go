package kotsubu

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/tetratelabs/wazero"
)

// What the JavaScript package makes of a file. reference.mjs writes these.
type reference struct {
	Name      string
	Operation string
	Options   struct {
		Width, Height int
		// A number or "auto"
		Quality  any
		Format   Format
		Accept   string
		Effort   string
		Colors   string
		Lossless any
		CPUMs    float64
		DPR      float64
		Fit      Fit
		Position *struct{ X, Y *float64 }
		Frame    *int
		// These are for callers, and not for the module.
		Plain bool
	}
	// What the file is, by its first bytes
	Kind   Format
	Result outcome
}

// JSON has no Infinity.
const noTimeLimit = -1e9

// The result of a call, for a comparison
type outcome struct {
	Code           ErrorCode
	Action         Action
	Format         Format
	ContentType    string
	Width, Height  int
	Frames         int
	Size           int
	SHA256         string
	ByteLength     int
	OriginalWidth  int
	OriginalHeight int
}

func outcomeOf(e *Engine, file []byte, r *reference) (outcome, error) {
	o := Options{Width: r.Options.Width, Height: r.Options.Height, Format: r.Options.Format, Accept: r.Options.Accept,
		DPR: r.Options.DPR, Fit: r.Options.Fit}
	if p := r.Options.Position; p != nil {
		// In JavaScript, a number that isn't there is the middle.
		o.Position = &Position{0.5, 0.5}
		if p.X != nil {
			o.Position.X = *p.X
		}
		if p.Y != nil {
			o.Position.Y = *p.Y
		}
	}
	if r.Options.Frame != nil {
		o.Still, o.Frame = true, *r.Options.Frame
	}
	switch v := r.Options.Quality.(type) {
	case string:
		o.Quality = AutoQuality
	case float64:
		o.Quality = int(v)
	}
	// The module can do more than callers can ask for, see ../native/test/wide.mjs.
	own := choices{effort: r.Options.Effort, colors: r.Options.Colors, time: time.Duration(math.Round(r.Options.CPUMs * float64(time.Millisecond)))}
	if r.Options.CPUMs == noTimeLimit || r.Options.CPUMs == 0 && own.effort == "small" {
		own.time = unlimited
	}
	if r.Options.Lossless != nil {
		own.lossless = fmt.Sprint(r.Options.Lossless)
	}
	if r.Options.Plain {
		o.Effort, o.Lossless = Effort(own.effort), own.lossless == "true"
	} else if own != (choices{}) {
		o.own = &own
	}
	ctx := context.Background()
	var image *Image
	var err error
	switch r.Operation {
	case "convert":
		image, err = e.Convert(ctx, file, &o)
	case "optimize":
		image, err = e.Optimize(ctx, file, &o)
	case "metadata":
		var info *Info
		if info, err = e.Metadata(ctx, file, &o); err == nil {
			return outcome{Format: info.Format, ContentType: info.ContentType, ByteLength: info.ByteLength, Width: info.Width,
				Height: info.Height, Frames: info.Frames, OriginalWidth: info.OriginalWidth, OriginalHeight: info.OriginalHeight}, nil
		}
	}
	if err != nil {
		var known *Error
		if !errors.As(err, &known) {
			return outcome{}, err
		}
		return outcome{Code: known.Code}, err
	}
	sum := sha256.Sum256(image.Data)
	return outcome{Action: image.Action, Format: image.Format, ContentType: image.ContentType, Width: image.Width, Height: image.Height,
		Frames: image.Frames, Size: len(image.Data), SHA256: hex.EncodeToString(sum[:])}, nil
}

func readBlock(r io.Reader) ([]byte, error) {
	var size [4]byte
	if _, err := io.ReadFull(r, size[:]); err != nil {
		return nil, err
	}
	block := make([]byte, binary.LittleEndian.Uint32(size[:]))
	_, err := io.ReadFull(r, block)
	return block, err
}

// openReference returns what reference.mjs writes. That needs Node.js and the whole repository. KOTSUBU_REFERENCE has arguments for it,
// for more files, or the name of a file with its output, for computers without Node.js.
func openReference(t *testing.T) io.Reader {
	arguments := strings.Fields(os.Getenv("KOTSUBU_REFERENCE"))
	if len(arguments) == 1 && !strings.HasPrefix(arguments[0], "-") {
		file, err := os.Open(arguments[0])
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { file.Close() })
		return file
	}
	if len(arguments) == 0 {
		if _, err := os.Stat("../src/api.mjs"); err != nil {
			t.Skip("The JavaScript package isn't here.")
		}
		if _, err := exec.LookPath("node"); err != nil {
			t.Skip("Node.js isn't here.")
		}
		arguments = []string{"--rules"}
	}
	node := exec.Command("node", append([]string{"testdata/reference.mjs"}, arguments...)...)
	node.Stderr = os.Stderr
	pipe, err := node.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := node.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := node.Wait(); err != nil {
			t.Error("reference.mjs: ", err)
		}
	})
	return pipe
}

// The JavaScript package is the definition of what this package does: the same bytes for the same options, and the same errors.
func TestSameAsJavaScript(t *testing.T) {
	compare(t, testEngine(t), 1)
}

// Where wazero can't compile, it interprets the code. That takes long, so this is only for a part of the small files.
func TestInterpreter(t *testing.T) {
	e, err := newEngine(context.Background(), Config{}, wazero.NewRuntimeConfigInterpreter())
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	compare(t, e, 20)
}

// compare looks at every file, or at one of so many that are small.
func compare(t *testing.T, e *Engine, every int) {
	pipe := openReference(t)
	type task struct {
		file []byte
		reference
	}
	tasks := make(chan task, 16)
	var workers sync.WaitGroup
	var images, refusals, differences atomic.Int64
	for range runtime.GOMAXPROCS(0) {
		workers.Add(1)
		go func() {
			defer workers.Done()
			for j := range tasks {
				got, err := outcomeOf(e, j.file, &j.reference)
				if got.Code != "" {
					refusals.Add(1)
				} else {
					images.Add(1)
				}
				if kind := identify(j.file); kind != j.Kind {
					differences.Add(1)
					t.Errorf("%s is %q instead of %q", j.Name, kind, j.Kind)
				}
				if got == j.Result {
					continue
				}
				if n := differences.Add(1); n <= 10 {
					options, _ := json.Marshal(j.Options)
					t.Errorf("%s of %s (%d bytes) with %s\n got %+v (%v)\nwant %+v", j.Operation, j.Name, len(j.file), options, got, err, j.Result)
					if folder := os.Getenv("KOTSUBU_KEEP"); folder != "" {
						os.WriteFile(filepath.Join(folder, "different-"+string(rune('a'+n))), j.file, 0o644)
					}
				}
			}
		}()
	}
	in := bufio.NewReaderSize(pipe, 1<<20)
	for i := 0; ; {
		line, err := readBlock(in)
		if err == io.EOF {
			break
		}
		var j task
		if err == nil {
			err = json.Unmarshal(line, &j.reference)
		}
		if err == nil {
			j.file, err = readBlock(in)
		}
		if err != nil {
			t.Error(err)
			break
		}
		if small := len(j.file) < 1<<18 && j.Result.Width*j.Result.Height*j.Result.Frames < 1<<18; every > 1 && !small {
			continue
		}
		if i%every == 0 {
			tasks <- j
		}
		i++
	}
	close(tasks)
	workers.Wait()
	t.Logf("%d results and %d refusals, %d of them different", images.Load(), refusals.Load(), differences.Load())
	if images.Load() == 0 {
		t.Error("There was nothing to compare.")
	}
}
