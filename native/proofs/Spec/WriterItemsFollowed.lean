/-! # What native/proofs/memory/vp8l-items.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Writer.ItemsFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- items_say_count() -/
def itemsSayCount (any : Any) (s : State) (x : Nat) : Nat :=
  ((1 + (((((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int) + 6) - 1).tdiv 6)) % 2 ^ 32).toNat

/-- items_say_number() -/
def itemsSayNumber (any : Any) (s : State) (x : Nat) (first : Nat) (k : Nat) : Nat :=
  ((if (k == 0) then ((first + ((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then ((x + (2 ^ 32 - 1)) % 2 ^ 32) else ((((2 * ((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int)) % 2 ^ 32).toNat + (((x + (2 ^ 32 - 1)) % 2 ^ 32) >>> ((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int).toNat)) % 2 ^ 32)) : Nat)) % 2 ^ 32) else ((((2112 + ((1 <<< ((if (decide ((((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int) - (6 * ((Int.bmod ((k : Nat) : Int) (2 ^ 32)) - 1))) < 6)) then (((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int) - (6 * ((Int.bmod ((k : Nat) : Int) (2 ^ 32)) - 1))) else 6) : Int).toNat) % 2 ^ 32)) % 2 ^ 32) + (((((x + (2 ^ 32 - 1)) % 2 ^ 32) &&& ((((1 <<< ((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int).toNat) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32)) >>> (6 * ((Int.bmod ((k : Nat) : Int) (2 ^ 32)) - 1)).toNat) &&& ((((1 <<< ((if (decide ((((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int) - (6 * ((Int.bmod ((k : Nat) : Int) (2 ^ 32)) - 1))) < 6)) then (((if (decide (((x + (2 ^ 32 - 1)) % 2 ^ 32) < 2)) then 0 else (30 - (31 - Nat.log2 ((x + (2 ^ 32 - 1)) % 2 ^ 32) : Int))) : Int) - (6 * ((Int.bmod ((k : Nat) : Int) (2 ^ 32)) - 1))) else 6) : Int).toNat) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32))) % 2 ^ 32)) : Nat)

end Kotsubu.Spec.Writer.ItemsFollowed
