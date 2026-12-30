#!/usr/bin/env bash
# All tests of the Go package, after build-go.sh. They compare it with the JavaScript package, which needs dist/ and `npm ci`.
set -euo pipefail
cd "$(dirname "$0")/../go"
[[ -z $(gofmt -l .) ]] || { echo "gofmt would change:" >&2; gofmt -l . >&2; exit 1; }
go vet ./...
go mod tidy -diff
# The server in the README
mkdir -p ../build/go
node -e 'console.log(require("fs").readFileSync("README.md", "utf8").match(/^package main[^]*?(?=^```)/m)[0])' > ../build/go/server.go
go build -o ../build/go/server ../build/go/server.go
go test -race ./...
tests=$PWD/../build/go
mkdir -p "$tests"
go test -c -o "$tests/go.test" .
# Other systems read this file, too.
files=(--rules --random="${COUNT:-6000}" --seed="${SEED:-1}")
node testdata/reference.mjs "${files[@]}" > "$tests/reference"
# The npm package has a module for each format, with other settings of the compiler.
node testdata/reference.mjs "${files[@]}" --npm | cmp - "$tests/reference"
KOTSUBU_REFERENCE=$tests/reference "$tests/go.test" -test.v -test.run SameAsJavaScript
# Does that comparison notice mistakes?
node testdata/planted.mjs "$tests/go.test"
go test -run '^$' -fuzz FuzzConvert -fuzztime "${FUZZ:-60s}" .
