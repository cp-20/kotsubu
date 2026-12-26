# perf.sh EVENTS VARIANT:STREAM...: counts for each run over the stream, without the start of node
P=$(ls /usr/lib/linux-tools/*/perf | sort | tail -1)
N="node --no-liftoff --wasm-enforce-bounds-checks trials-png/loop.mjs"
E=$1; shift
for x in "$@"; do v=${x%:*} s=${x#*:}
for n in 1 101; do $P stat -x, -e $E $N $v $s $n 2>&1 >/dev/null | awk -F, '{print $3, $1}' > build/inf/perf.$n; done
echo "$x $(paste -d' ' build/inf/perf.1 build/inf/perf.101 | awk '{printf "%s %.3fM  ", $1, ($4-$2)/1e8}')"; done
