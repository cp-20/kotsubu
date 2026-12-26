import Spec.Vp8ModeDecisions

/-! The tables and results of the programs for the first partition, for test/readers/vp8-modes.mjs.
The byte order is that of WebAssembly. The C array has room for six unused mode numbers. -/

open Kotsubu.Spec Kotsubu.Spec.Vp8 Kotsubu.Spec.Vp8.Places

private def bytes (xs : Array Nat) : IO Unit :=
  IO.println (String.intercalate " " (xs.toList.map toString))

private def tables : IO Unit := do
  bytes meanSteps
  bytes (waveSteps.flatMap fun n => #[n % 256, n / 256])
  for p in #[defaultCoeffProbs, coeffUpdateProbs] do
    bytes p.flatten.flatten.flatten
  bytes ((Array.range 16).flatMap fun a => (Array.range 16).flatMap fun l =>
    if a < 10 && l < 10 then modeProbs a l else .replicate 9 0)

private def coder (c : Coder) : Array Nat := #[c.bit, c.range, c.value]

/-- Keep the entire 64-bit word, up to and including the first request
    beyond the end. Alternate ordinary bits with changing probabilities. -/
private def decisions (size : Nat) : Array Nat := Id.run do
  let data : File := ⟨(Array.range size).map fun i => (37 * i + 3 * size).toUInt8⟩
  let mut out := #[]
  let mut b : Buffer := ⟨0, 255, 2 ^ 63⟩
  for i in [:32 * size + 16] do
    let p := if i % 2 = 1 then 128 else (73 * i + 19 * size) % 256
    let (bit, missing, next) := Availability.checked data p b
    out := out ++ #[bit.toNat, missing.toNat, next.pos, next.range, next.value]
    b := next
    if missing then break
  return out

/-- Eight bytes for the caller's arguments and choice of place, then the frame alone.
    The results include all eight slots and the state behind each row of modes. -/
private def frame (input : File) : Array Nat := Id.run do
  let f := input.extract 8 input.size
  let w := little16 input 0
  let h := little16 input 2
  let keep := little16 input 4
  let some o := vp8Open f w h keep | return #[422]
  let l := o.layout
  let s := o.settings
  let mut out := #[0, o.width, o.height, l.across, l.down, l.kept, l.room, l.stride, l.colorStride, l.u, l.v,
    o.first.first, o.first.stop, s.lastPart, o.parts.bytes, (o.tableInputs 3000).size]
  for span in o.parts.spans do
    out := out ++ #[span.first, span.stop, (span.first == span.stop).toNat]
  out := out.push s.modes.segments.isSome.toNat ++ s.modes.segments.getD #[]
  out := out ++ #[s.modes.skip.isSome.toNat, s.modes.skip.getD 0, s.simple.toNat]
  for a in s.limits.flatten do
    out := out ++ #[a.outer, a.inner, a.interior, a.rough, a.level]
  for (a, b) in s.steps.flatten do
    out := out ++ #[a, b]
  out := out ++ s.chances.flatten ++ coder o.coder
  let mut c := o.coder
  let mut above := Array.replicate l.across dcEdge
  for _ in [:l.down] do
    let (r, next) := readModes s.modes (o.first.data f) { above } c
    above := r.above
    c := next
    for m in r.modes do
      out := out ++ #[m.segment, m.skipped.toNat, m.brightness, m.color] ++ m.small
    out := out ++ above.flatten ++ coder c
  return out

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← tables
  if args == ["--decisions"] then
    for size in [:33] do bytes (decisions size)
    return
  for name in args do
    bytes (frame (← IO.FS.readBinFile name))
