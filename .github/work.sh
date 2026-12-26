set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(

declare -A trees; for t in  t3/list-after=39cdef70191c8aa0156954c7e64b57b6291f622a; do trees[${t%%=*}]=${t#*=}; done
jobs=(t3/list-after!planted:1/3 t3/list-after!planted:2/3 t3/list-after!planted:3/3 t3/list-after!planted:programs t3/list-after!simd:1/4 t3/list-after!simd:2/4 t3/list-after!simd:3/4 t3/list-after!simd:4/4 t3/list-after:1/2 t3/list-after:2/2); job=${jobs[PART - 1]}; code=0; echo "job $job"
# The loop counts with the files of all C and format tests, as in the job "module" of ci.yml, and a new table
loops() {
    export BUILD_DIR=$PWD/build/native KEEP=$PWD/build/keep L=$OUT/logs ANY_CPUS=1; mkdir -p "$KEEP" "$L"
    OUT_DIR=$PWD/build/wasm bash native/compact.sh > "$L/module.txt" 2>&1 && cp build/wasm/raster.{wasm,mjs} dist/wasm/ && cp -r src/. dist/ || { tail -20 "$L/module.txt"; return 1; }
    { bash native/test/references.sh && (cd native/proofs && lake build); } > "$L/lean.txt" 2>&1 || { tail -20 "$L/lean.txt"; return 1; }
    echo "built after $SECONDS s"
    one() { local name=$1; shift; "$@" > "$L/$name.txt" 2>&1; local c=$?; echo "$name: exit $c after $SECONDS s"; [ $c = 0 ] || { echo "$name" >> "$L/failed"; tail -n 15 "$L/$name.txt"; }; }; export -f one
    # Groups share the files that they build. All tests that nobody has named here are in the last one.
    local lossy="webp vp8 vp8-levels vp8-modes trails" stills="bmp jpeg squares png worst profiles" others
    others=$(bash native/test/readers/run.sh --list | grep -vxE "$(tr " " "|" <<< "$lossy $stills")" | tr "\n" " "); echo "others: $others"
    { echo "c-vp8l-reader bash native/test/run.sh vp8l-reader"; echo "c-jpeg bash native/test/run.sh jpeg"
      echo "lossy bash native/test/readers/run.sh $lossy"; echo "stills bash native/test/readers/run.sh $stills"
      echo "others bash native/test/readers/run.sh $others"
      sed -n "s/^names=(\(.*\))$/\1/p" native/test/run.sh | tr " " "\n" | grep -vxE "jpeg|vp8l-reader" | sed "s|.*|c-& bash native/test/run.sh &|"; } | xargs -P 5 -I{} bash -c "one {}"
    echo "C tests: $(ls "$L" | grep -c "^c-") of $(sed -n "s/^names=(\\(.*\\))$/\\1/p" native/test/run.sh | wc -w) ran. Format tests: $(cat "$L"/{lossy,stills,others}.txt | grep -c "^== ") of $(bash native/test/readers/run.sh --list | wc -l) ran"
    echo "$(ls "$KEEP" | wc -l) files, $(du -sh "$KEEP" | cut -f1)"
    COUNT=1 OUT_DIR=$BUILD_DIR/counted bash native/compact.sh > "$L/counted.txt" 2>&1 || { tail -20 "$L/counted.txt"; return 1; }
    local code=0; node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --files "$KEEP" || code=$?; echo "table: exit $code after $SECONDS s"
    cp native/test/passes.txt "$OUT/passes-before.txt"
    node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --files "$KEEP" --rounds 3000 --write > "$L/write.txt" 2>&1; echo "new table: exit $? after $SECONDS s"; cp native/test/passes.txt "$OUT/passes.txt"
    [ ! -s "$L/failed" ] || { echo "failed: $(tr "\n" " " < "$L/failed")"; return 1; }
    return $code
}
# What else belongs to a complete check: the package, the tests in JavaScript, and the checks of the provers
rest() {
    export BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/wasm L=$OUT/logs ANY_CPUS=1; mkdir -p "$L"
    bash native/compact.sh > "$L/module.txt" 2>&1 && cp build/wasm/raster.{wasm,mjs} dist/wasm/ && cp -r src/. dist/ || { tail -20 "$L/module.txt"; return 1; }
    { bash native/test/references.sh && (cd native/proofs && lake build); } > "$L/lean.txt" 2>&1 || { tail -20 "$L/lean.txt"; return 1; }
    echo "built after $SECONDS s"
    one() { local name=$1; shift; "$@" > "$L/$name.txt" 2>&1; local c=$?; echo "$name: exit $c after $SECONDS s"; [ $c = 0 ] || { echo "$name" >> "$L/failed"; tail -n 15 "$L/$name.txt"; }; }; export -f one
    tables() { node native/vp8/tables.mjs "$BUILD_DIR/webp/src" | cmp native/vp8/tables.h -; }
    sanitized() { SANITIZE=1 OUT_DIR=$BUILD_DIR/sanitized bash native/compact.sh > "$L/sanitized-module.txt" 2>&1 && node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs" && node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs"; }; export -f tables sanitized
    printf "%s\n" "vectors node native/test/vectors.mjs" "missing node native/proofs/memory/prove.mjs --missing" "lean-mjs node native/proofs/memory/lean.mjs" \
        "provers node --test native/proofs/memory/slice.test.mjs native/proofs/memory/lean.test.mjs" "plans bash native/proofs/check.sh" "bench npm run bench:check" "types npm run test:types" "simd bash native/test/simd.sh" "$(sed -nE "s|^ *node native/test/([a-z0-9-]+)\.mjs\$|\1 node native/test/\1.mjs|p" scripts/test-native.sh)" "tables tables" "sanitized sanitized" \
        $(ls test/*.test.mjs | sed "s|.*/\(.*\).test.mjs|js-\1:node:--test:&|") | sed "/^js-/s/:/ /g" | xargs -P 4 -I{} bash -c "one {}"
    (cd native/proofs && lake exe terms) | cmp - native/test/definitions.txt || echo definitions >> "$L/failed"
    [ ! -s "$L/failed" ] || { echo "failed: $(tr "\n" " " < "$L/failed")"; return 1; }
}
# Trials of the tools for the SIMD proofs. 1: all checks of the tools, and mistakes in the rule for any_true. 2 and 3: how long each statement of these proofs takes
trial() {
    export BUILD_DIR=$PWD/build/native ANY_CPUS=1; mkdir -p "$BUILD_DIR/proven" build/kernels
    # Print all statements that take longer than a second, and skip the wrong functions.
    slow() { sed -i 's/^        if (!isRight(statement, known)) throw new Refused/        const t0 = performance.now(), ok = isRight(statement, known), t1 = (performance.now() - t0) \/ 1000; if (t1 > 1) console.log("SLOW", name, JSON.stringify([...values]).slice(0, 60), proof.length, t1.toFixed(1), "s", String(formula).replace(\/\\s+\/g, " ").slice(0, 90));\n&/; s/^        await checkFaults();$/        \/\/ no faults/' "$1/prove.mjs"; }
    proofs_of() { # NAME...
        KERNELS=$PWD/build/kernels bash native/test/prove.sh "$1" > "$OUT/first.txt" 2>&1; echo "$1: exit $? after $SECONDS s"; grep ": .* cases" "$OUT/first.txt"
        rm -rf native/slow; cp -r native/test native/slow; slow native/slow; shift
        PROVEN=/nonexistent node native/slow/prove.mjs build/kernels/proofs "$@" > "$OUT/slow.txt" 2>&1; echo "$*: exit $? after $SECONDS s"; grep -v SLOW "$OUT/slow.txt" | tail -n 12 | cut -c1-300; grep SLOW "$OUT/slow.txt" | sort -t' ' -k5,5nr | head -n 25
    }
    case ${shard%%/*} in
    1)  node native/test/vectors.mjs | tail -n 1; bash native/test/prove.sh tools > "$OUT/tools.txt" 2>&1; echo "tools: exit $? after $SECONDS s"; tail -n 6 "$OUT/tools.txt" | cut -c1-300
        for v in right any-known only-first; do
            d=build/planted-$v; rm -rf $d; cp -r native/test $d; mkdir -p build/programs-$v
            [ $v != any-known ] || sed -i 's/if (parts.some(part => isKnown(part) \&\& part)) return 1;/if (parts.some(part => isKnown(part))) return 1;/' $d/symbolic.mjs
            [ $v != only-first ] || sed -i 's/if (parts.some(part => isKnown(part) \&\& part)) return 1;/if (isKnown(parts[0])) return parts[0] ? 1 : 0;/' $d/symbolic.mjs
            node $d/instructions.mjs build/programs-$v > "$OUT/instructions-$v.txt" 2>&1; code1=$?; echo "instructions, $v ($(cmp -s native/test/symbolic.mjs $d/symbolic.mjs && echo same || echo changed)): exit $code1 after $SECONDS s; $(tail -n 1 "$OUT/instructions-$v.txt" | cut -c1-250)"
        done ;;
    2)  proofs_of "jpeg_white(1)" jpeg_levels ;;
    3)  proofs_of planes_words planes_put planes_columns planes_copied ;;
    esac
}
sources() { # BRANCH: its native/ instead of the one that is there
    find native -mindepth 1 -maxdepth 1 | xargs rm -rf; tar -xzf "native-${1//\//_}.tar.gz"; git add -A native > /dev/null 2>&1
    [ "$(git write-tree --prefix=native/)" = "${trees[$1]}" ] || { echo "this is another version of $1"; exit 9; }; echo "native/ is the one of $1"
}
also=; for f in known-*.tar.gz; do [ -f $f ] || continue; r=${f#known-}; r=known/${r%%-*}; [ -d $r ] || { mkdir -p $r; also="$also --also $PWD/$r"; }; tar -xzf $f -C $r; done; echo "$(find known -name proven 2> /dev/null | wc -l) known results"
shard=1/1; [[ $job != *:* ]] || shard=${job#*:}; what=${job%%:*}
case $what in
*!loops) sources "${what%!*}"; loops || code=$? ;;
*!planted) sources "${what%!*}"; bash scripts/test-planted.sh $shard > "$OUT/planted.txt" 2>&1 || code=$?; grep -E "^(accepted|NOT |[0-9]+ of [0-9]+ mistakes)" "$OUT/planted.txt" | cut -c1-300; echo "planted: exit $code after $SECONDS s" ;;
*!simd) sources "${what%!*}"; export BUILD_DIR=$PWD/build/native; mkdir -p "$BUILD_DIR/proven"; gzip -dc simd-known.json.gz > "$BUILD_DIR/proven/proven.json" || rm "$BUILD_DIR/proven/proven.json"
    if [ "$shard" = stages ]; then
        pids=(); for s in ways tools twins; do bash native/test/prove.sh $s > "$OUT/$s.txt" 2>&1 & pids+=("$!"); done
        for s in ways tools twins; do c=0; wait "${pids[0]}" || c=$?; pids=("${pids[@]:1}"); echo "$s: exit $c after $SECONDS s"; tail -n 12 "$OUT/$s.txt" | cut -c1-400; [ $c = 0 ] || code=$c; done
        cp "$BUILD_DIR"/proven/{tools,twins} "$OUT/" 2> /dev/null; exit $code
    fi
    names=(); case $job in *:*/*) mapfile -t names < <(node simd-part.mjs $shard "$BUILD_DIR/proven/proven.json"); [ ${#names[@]} -gt 0 ] || exit 8 ;; *:*) IFS=, read -ra names <<< "$shard" ;; esac
    bash native/test/prove.sh "${names[@]}" > "$OUT/simd.txt" 2>&1 || code=$?; tail -n 60 "$OUT/simd.txt"; cp "$BUILD_DIR/proven/proven.json" "$OUT/" 2> /dev/null; echo "simd: exit $code after $SECONDS s" ;;
*!trial) sources "${what%!*}"; trial || code=$? ;;
*!rest) sources "${what%!*}"; rest || code=$? ;;
*) for b in ${what//+/ }; do sources $b; node native/proofs/memory/prove.mjs $also --shard $shard --jobs 4 --lines 60 || code=$?; done
    (cd build/native/memory && find . -name proven | tar -czf "$OUT/proven.tar.gz" -T -) ;;
esac
exit $code
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
