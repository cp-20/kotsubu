cp native/jpeg-steps.h build/steps.keep
for n in later_steps first_entries rest_steps; do cp build/steps.keep native/jpeg-steps.h; PART=1 LIMIT=300 node trials-lanes/try.mjs jpeg-steps.h $n "z3; separate; cases WIDE_TABLE" | grep -v '^$'; done; cp build/steps.keep native/jpeg-steps.h
