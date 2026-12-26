import Spec.Vp8HeaderPlaces

/-! The tables used by the programs for the first partition, for test/readers/vp8-modes.mjs.
The byte order is that of WebAssembly. The C array has room for six unused mode numbers. -/

open Kotsubu.Spec Kotsubu.Spec.Vp8 Kotsubu.Spec.Vp8.Places

private def bytes (xs : Array Nat) : IO Unit :=
  IO.println (String.intercalate " " (xs.toList.map toString))

def main : IO Unit := do
  bytes meanSteps
  bytes (waveSteps.flatMap fun n => #[n % 256, n / 256])
  for p in #[defaultCoeffProbs, coeffUpdateProbs] do
    bytes p.flatten.flatten.flatten
  bytes ((Array.range 16).flatMap fun a => (Array.range 16).flatMap fun l =>
    if a < 10 && l < 10 then modeProbs a l else .replicate 9 0)
