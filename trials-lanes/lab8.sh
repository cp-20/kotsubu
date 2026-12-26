cp native/jpeg-steps.h build/steps.keep
for p in 1 2 3; do cp build/steps.keep native/jpeg-steps.h; PART=$p LIMIT=150 node trials-lanes/try.mjs jpeg-steps.h rest_entries "separate; cases WIDE_TABLE" "separate; no-tables; cases WIDE_TABLE" "cases WIDE_TABLE" | grep -v '^$'; done; cp build/steps.keep native/jpeg-steps.h
