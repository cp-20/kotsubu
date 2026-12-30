/-! # What native/proofs/memory/webp-accepted.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Webp.AcceptedFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- webp_accept_anmf() -/
def webpAcceptAnmf (any : Any) (s : State) (size : Nat) : Int :=
  ((decide (size ≥ 16)).toNat : Int)

/-- webp_accept_picture() -/
def webpAcceptPicture (any : Any) (s : State) (d : Nat → Nat) (size : Nat) (lossless : Int) : Int :=
  (((if (lossless != 0) then ((decide (size ≥ 5)) && ((((d 0) : Nat) : Int) == 47)) else (((((((decide (size ≥ 10)) && ((Int.tmod (((d 0) : Nat) : Int) 2) == 0)) && ((((d 3) : Nat) : Int) == 157)) && ((((d 4) : Nat) : Int) == 1)) && ((((d 5) : Nat) : Int) == 42)) && (((((d 6) + ((256 * (d 7)) % 2 ^ 32)) % 2 ^ 32) % 16384) != 0)) && (((((d 8) + ((256 * (d 9)) % 2 ^ 32)) % 2 ^ 32) % 16384) != 0))) : Bool).toNat : Int)

/-- webp_accept_place() -/
def webpAcceptPlace (any : Any) (s : State) (w : Int) (h : Int) (x : Int) (y : Int) (width : Int) (height : Int) : Int :=
  (((decide ((x + width) ≤ w)) && (decide ((y + height) ≤ h))).toNat : Int)

end Kotsubu.Spec.Webp.AcceptedFollowed
