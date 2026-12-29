package kotsubu

import (
	"context"
	"sync"
	"testing"
)

var forTests struct {
	once   sync.Once
	engine *Engine
	err    error
}

// testEngine returns the engine that all tests share, because compiling takes a while.
func testEngine(t testing.TB) *Engine {
	t.Helper()
	forTests.once.Do(func() { forTests.engine, forTests.err = New(context.Background(), Config{}) })
	if forTests.err != nil {
		t.Fatal(forTests.err)
	}
	return forTests.engine
}
