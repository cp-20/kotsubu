# epyc.sh 'COMMAND': for gha. Gets the pictures, makes the streams, and runs the command with them in ../streams
grep -m1 'model name' /proc/cpuinfo
node trials-png/get.mjs $PWD/../pictures && PART= PICTURES=$PWD/../pictures/ node trials-png/streams.mjs ../streams || exit 1
eval "$1"
