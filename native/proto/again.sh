#!/usr/bin/env bash
# again.sh: gha -p 3: the last two parts of the times, and one job of the judge with the encoder before this branch
{
cd "$(dirname "$0")/../.."
case $PART in
1|2) PART=$((PART + 1)) PARTS=10 bash native/proto/whole.sh ;;
3) rm -rf native/vp8; cp -r native/vp8old native/vp8; sed -i 's/^6) .*/6) module; bash native\/test\/readers\/run.sh judge > "$OUT\/first.txt" 2>\&1; CPUS=4 node native\/test\/readers\/judge.mjs 1500 77 > "$OUT\/second.txt" 2>\&1; grep -n "format\\":\\"png" "$OUT\/second.txt" | cut -c1-400 ;;/' native/proto/checks.sh; bash -n native/proto/checks.sh && PART=6 bash native/proto/checks.sh ;;
esac
exit; }
