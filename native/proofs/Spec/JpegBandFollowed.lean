/-! # What native/proofs/memory/jpeg-band.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.BandFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_band_wave() -/
def jpegBandWave (any : Any) (s : State) (first : Nat) (last : Nat) (i : Nat) : Nat :=
  ((decide (first ≤ i)) && (decide (i ≤ last))).toNat

/-- jpeg_band_skip() -/
def jpegBandSkip (any : Any) (s : State) (ends : Nat) (room : Nat) : Nat :=
  ((if (decide (ends < room)) then ends else room) : Nat)

/-- jpeg_band_left() -/
def jpegBandLeft (any : Any) (s : State) (ends : Nat) (done : Nat) : Nat :=
  ((ends + (2 ^ 32 - done)) % 2 ^ 32)

end Kotsubu.Spec.Jpeg.BandFollowed
