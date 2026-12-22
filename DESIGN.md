# Benchmark report

| View | Reader's question | First useful answer |
| --- | --- | --- |
| Comparison | Which implementation produces the fewest bytes at my quality setting? | Three quality groups use one scale, with raw ratios and source size. |
| Workload | How do animations, photos and graphics differ? | A single workload control updates the entire comparison. |
| Runtime | Can this workload fit my CPU or memory budget? | CPU distributions, observed share within 10 ms and separate memory measurements. |
| Inspection | Are the conversions comparable? | Show geometry, time, loop changes, the actual WebP bitstream mode and retained originals. |

## Review checklist

- Show Q90, Q95 and Q100 on the same scale. Use output bytes divided by
  source bytes, with a marker at the original size. Allow values over 100%.
- Keep forced conversion and choosing the smallest representation distinct.
  Include the current and previous baseline versions on the same inputs.
- Keep measured Worker CPU, repeated conversion cost, process RSS, Wasm capacity
  and upload size distinct. Include the measurement environment with the data.
- Use one accent for Kotsubu and visible direct labels for each series. Keep
  all controls usable without hover. Check light and dark variants at phone
  and wide widths.
- The report must work as a single local file. Keep raw pixels, retrieved
  content, local paths and account identifiers out of published data.

The tests under `bench/` check the measurement matrix, byte accounting,
independent output checks, chart scales and the generated report. The release
checklist includes a visual review of both responsive layouts and themes.
