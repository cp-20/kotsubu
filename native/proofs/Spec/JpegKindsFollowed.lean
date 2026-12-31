/-! # What native/proofs/memory/jpeg-kinds.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.KindsFollowed

structure Meaning where
  code : Nat
  symbol : Nat
  plain : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_kind_match() -/
def jpegKindMatch (any : Any) (s : State) (kind : Nat) (type : Nat) (m : Meaning) : Int :=
  (((if (type == 0) then (((m.code == (((kind / 16) % 16) % 2)) && (m.symbol == (kind % 16))) && (m.plain == (kind % 16))) else ((if ((type == 2) && (decide (kind ≥ 256))) then (((((m.code : Nat) : Int) == 2) && (((m.symbol : Nat) : Int) == 0)) && (m.plain == (kind % 16))) else ((if ((kind % 16) == 15) then (((((m.code : Nat) : Int) == 4) && (((m.symbol : Nat) : Int) == 0)) && (m.plain == ((if (decide (((((kind / 16) % 16) + 1) % 2 ^ 32) ≤ (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat)) then ((((kind / 16) % 16) + 1) % 2 ^ 32) else (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat) : Nat))) else ((if ((type == 3) && ((kind % 16) == 11)) then (((m.code == (kind / 256)) && (m.symbol == ((kind / 16) % 16))) && (m.plain == ((if (decide (((kind / 16) % 16) ≤ (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat)) then ((kind / 16) % 16) else (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat) : Nat))) else ((if (!((kind % 16) != 0)) then (((m.code == ((2 + (kind / 256)) % 2 ^ 32)) && (m.symbol == ((16 * ((kind / 16) % 16)) % 2 ^ 32))) && (m.plain == ((if ((type == 3) || (((kind / 16) % 16) == 15)) then 0 else ((if (decide (((kind / 16) % 16) ≤ (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat)) then ((kind / 16) % 16) else (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat) : Nat)) : Nat))) else (((m.code == ((2 + (kind / 256)) % 2 ^ 32)) && (m.symbol == ((((16 * ((kind / 16) % 16)) % 2 ^ 32) + ((if (type == 2) then 1 else (kind % 16)) : Nat)) % 2 ^ 32))) && (m.plain == ((if (decide ((kind % 16) ≤ (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat)) then (kind % 16) else (((if (type == 3) then 7 else ((if (type == 2) then 16 else 8) : Int)) : Int) % 2 ^ 32).toNat) : Nat)))) : Bool)) : Bool)) : Bool)) : Bool)) : Bool).toNat : Int)

end Kotsubu.Spec.Jpeg.KindsFollowed
