/-! # What native/proofs/memory/jpeg-progress.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.DcFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_dc_change() -/
def jpegDcChange (any : Any) (s : State) (word : Nat) (block : Nat) (parts : Nat) (part : Nat) (low : Nat) : Nat :=
  ((if (decide (((((block * parts) % 2 ^ 32) + part) % 2 ^ 32) ≥ 64)) then 0 else (((((word >>> ((63 + (2 ^ 32 - ((((block * parts) % 2 ^ 32) + part) % 2 ^ 32))) % 2 ^ 32)) &&& 1) % 2 ^ 32) <<< low) % 2 ^ 32)) : Nat)

end Kotsubu.Spec.Jpeg.DcFollowed
