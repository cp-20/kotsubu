/-! # What native/proofs/memory/apng-accepted.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.AcceptedFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- apng_accept_control() -/
def apngAcceptControl (any : Any) (s : State) (size : Nat) : Int :=
  ((size == 26).toNat : Int)

/-- apng_accept_place() -/
def apngAcceptPlace (any : Any) (s : State) (across : Nat) (down : Nat) (x : Nat) (y : Nat) (w : Nat) (h : Nat) : Int :=
  (((((w != 0) && (h != 0)) && (decide (((x + w) % 2 ^ 64) ≤ across))) && (decide (((y + h) % 2 ^ 64) ≤ down))).toNat : Int)

/-- apng_accept_cut() -/
def apngAcceptCut (any : Any) (s : State) (name : Nat) : Int :=
  (((name == 1229278788) || (name == 1717785676)).toNat : Int)

/-- apng_accept_short() -/
def apngAcceptShort (any : Any) (s : State) (name : Nat) (length : Nat) : Int :=
  (((name == 1717846356) && (decide (length < 4))).toNat : Int)

/-- apng_accept_bytes() -/
def apngAcceptBytes (any : Any) (s : State) (name : Nat) (length : Nat) : Nat :=
  ((if (name == 1229209940) then length else ((if ((name == 1717846356) && (decide (length ≥ 4))) then ((length + (2 ^ 32 - 4)) % 2 ^ 32) else 0) : Nat)) : Nat)

/-- apng_accept_shared() -/
def apngAcceptShared (any : Any) (s : State) (name : Nat) (length : Nat) : Nat :=
  ((if ((name == 1229209940) || (name == 1717846356)) then 0 else ((length + 12) % 2 ^ 32)) : Nat)

end Kotsubu.Spec.Png.AcceptedFollowed
