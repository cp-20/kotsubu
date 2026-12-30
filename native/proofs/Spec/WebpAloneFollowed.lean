/-! # What native/proofs/memory/webp-alone.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Webp.AloneFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- webp_alone_next() -/
def webpAloneNext (any : Any) (s : State) (index : Nat) (gone : Nat) (alone : Nat) (covered : Nat) (full : Nat) (blend : Nat) («opaque» : Nat) : Nat :=
  ((if (((!(index != 0)) || ((gone != 0) && ((alone != 0) || (covered != 0)))) || ((full != 0) && ((!(blend != 0)) || («opaque» != 0)))) then 1 else 0) : Nat)

/-- webp_alone_mix() -/
def webpAloneMix (any : Any) (s : State) (blend : Nat) (only : Nat) : Nat :=
  ((if ((blend != 0) && (!(only != 0))) then 1 else 0) : Nat)

end Kotsubu.Spec.Webp.AloneFollowed
