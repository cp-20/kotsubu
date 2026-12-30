/-! # What native/proofs/memory/jpeg-corrections.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.AcFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_correct() -/
def jpegCorrect (any : Any) (s : State) (level : Int) (bit : Int) (one : Int) : Int :=
  (level + ((if (bit != 0) then ((if (decide (level < 0)) then (-one) else one) : Int) else 0) : Int))

/-- jpeg_begin() -/
def jpegBegin (any : Any) (s : State) (negative : Int) (one : Int) : Int :=
  ((if (negative != 0) then (-one) else one) : Int)

/-- jpeg_band() -/
def jpegBand (any : Any) (s : State) (bits : Nat) (suffix : Nat) : Nat :=
  ((((1 <<< bits) % 2 ^ 32) + suffix) % 2 ^ 32)

end Kotsubu.Spec.Jpeg.AcFollowed
