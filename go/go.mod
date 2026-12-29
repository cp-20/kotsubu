module github.com/cp-20/kotsubu/go

go 1.25.0

// Not 1.12.0: it gives wrong numbers for i32.rem_u on arm64, which stops the conversion of some pictures
// (github.com/tetratelabs/wazero/pull/2508). The first release after it is fine.
require github.com/tetratelabs/wazero v1.12.1-0.20261207235831-403749ff39e0

require golang.org/x/sys v0.44.0 // indirect
