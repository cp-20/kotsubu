/-! # What native/proofs/memory/jpeg-before.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.BeforeFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_before_byte() -/
def jpegBeforeByte (any : Any) (s : State) (data : Nat → Nat) (first : Nat) (stop : Nat) (p : Nat) : Nat :=
  if ((((data p) : Nat) : Int) != 255) then
    ((p == first) || ((((data ((p + (2 ^ 32 - 1)) % 2 ^ 32)) : Nat) : Int) != 255)).toNat
  else
    ((decide (((stop + (2 ^ 32 - p)) % 2 ^ 32) ≥ 2)) && ((((data ((p + 1) % 2 ^ 32)) : Nat) : Int) == 0)).toNat

/-- jpeg_before_resume() -/
def jpegBeforeResume (any : Any) (s : State) (data : Nat → Nat) (first : Nat) (p : Nat) (marker : Int) : Nat :=
  if (((((marker != 0) && (decide (p ≥ 2))) && (decide (first ≤ ((p + (2 ^ 32 - 2)) % 2 ^ 32)))) && ((data ((p + (2 ^ 32 - 1)) % 2 ^ 32)) != 0)) && ((((data ((p + (2 ^ 32 - 2)) % 2 ^ 32)) : Nat) : Int) == 255)) then
    ((p + (2 ^ 32 - 2)) % 2 ^ 32)
  else
    p

end Kotsubu.Spec.Jpeg.BeforeFollowed
