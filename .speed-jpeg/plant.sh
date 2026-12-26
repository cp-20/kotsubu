# Mistakes in lane_singles, one after the other, only in the copy on the server: does the C test notice them?
f=native/jpeg-lanes.h; cp $f /tmp/lanes-83f7.h
one() { cp /tmp/lanes-83f7.h $f; node -e 'const fs=require("fs"),[f,a,b]=process.argv.slice(1);const s=fs.readFileSync(f,"utf8");if(s.split(a).length!==2)throw new Error("not once: "+a);fs.writeFileSync(f,s.replace(a,()=>b))' $f "$2" "$3" || return; out=$(timeout 200 bash native/test/run.sh jpeg 100 1 2>&1); e=$?; echo "$1: exit $e, $(grep -iE 'lanes:|wrong:|differ|FAIL|error|round|blocks with' <<< "$out" | grep -v INFO | head -1 | cut -c1-160)"; }
one "a code that goes beyond the block" 'if (!e || passed > left)' 'if (!e || passed > left + 1)'
one "no new word" 'if (__builtin_expect(bit - loaded > 57 - SINGLE_BITS - 15, 0))' 'if (0)'
one "no large values" 'if (__builtin_expect(value != (int8_t) value, 0))' 'if (0)'
one "zeros stay as they were" 'memset(last - 15, 0, 16);' ''
one "one bit too many at a full block" '	x -= at_place(bit - start) + from_low((open - left) << AT_LEFT);' '	x -= at_place(bit - start + !left) + from_low((open - left) << AT_LEFT);'
one "only the first full lane" 'full; full &= full - 1)' 'full; full = 0)'
one "one place off" '*const at = last + 1 - passed;' '*const at = last - passed;'
cp /tmp/lanes-83f7.h $f; rm /tmp/lanes-83f7.h
