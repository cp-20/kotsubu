/-! # What native/proofs/memory/apng-copy.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.CopyFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- apng_copy_origin() -/
def apngCopyOrigin (any : Any) (s : State) («at» : Nat) (name : Nat) (k : Nat) : Nat :=
  ((((«at» + ((if (name == 1717846356) then 12 else 8) : Nat)) % 2 ^ 32) + k) % 2 ^ 32)

/-- apng_copy_backup() -/
def apngCopyBackup (any : Any) (s : State) (name : Nat) (length : Nat) (gone : Nat) : Int :=
  ((((name == 1717785676) && (length == 26)) && (gone == 2)).toNat : Int)

end Kotsubu.Spec.Png.CopyFollowed
