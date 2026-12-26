# all.sh LABEL MACHINES "GROUP=NAME,NAME ...": gha.sh on so many machines of GitHub, then the table of those with EPYC
set -euo pipefail
w=$HOME/.local/share/kotsubu-workers; LINES_EACH=2 $w/gha -p $2 -t 15 -T emscripten $1 "bash try-resize/gha.sh '$3'" || true
node try-resize/epyc.mjs $(ls -td $w/reports/gha/*-$1-* | head -1) "$3"
d=$(ls -td $w/reports/gha/*-$1-* | head -1); for f in $(ls $d/out-*/hot.txt | head -2); do echo; grep -h "Model name" $(dirname $f)/log.txt; grep -v Killed $f | cut -c1-330; done
