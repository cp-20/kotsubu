# knobs.sh "NAME SED-EXPRESSION"...: variants of vp8l-any.c
i=0; list=
while IFS='|' read -r name e; do [ -n "$name" ] || continue; rm -rf rig/k-$name; cp -r native rig/k-$name; sed -i "$e" rig/k-$name/vp8l-any.c; cmp -s native/vp8l-any.c rig/k-$name/vp8l-any.c && echo "$name: no change"; bash rig/rigb.sh $name rig/k-$name; list="$list $name=rig/rig-$name.mjs"; done
echo $list > rig/knobs.list
