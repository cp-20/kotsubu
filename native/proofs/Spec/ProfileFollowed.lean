/-! # What native/proofs/memory/profile-tags.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Profile.Followed

def tags : Array Nat := #[1918392666, 1733843290, 1649957210, 1918128707, 1733579331, 1649693251, 1684370275, 1668313716, 2004119668, 1651208308, 1667785060, 1667789421, 1684893284, 1684890724, 1987405156, 1986618743, 1819635049, 1835360627, 1952801640, 1685283693, 1835365473]

def primaries : Array (Array Int) := #[#[28578, 14581, 912], #[25241, 46981, 6362], #[9376, 3972, 46799]]

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- profile_samples() -/
def profileSamples (any : Any) (s : State) : Nat :=
  256

/-- profile_tag() -/
def profileTag (any : Any) (s : State) (k : Nat) : Nat :=
  tags[k]!

/-- profile_primary() -/
def profilePrimary (any : Any) (s : State) (channel : Nat) (i : Nat) : Int :=
  primaries[channel]![i]!

/-- profile_curve() -/
def profileCurve (any : Any) (s : State) (type : Nat) (size : Nat) (n : Nat) (form : Nat) : Int :=
  (((decide (size ≥ 12)) && (((type == 1668641398) && ((decide (n ≥ 2)) && (decide (n ≤ (((size + (2 ^ 32 - 12)) % 2 ^ 32) / 2))))) || (((type == 1885434465) && ((form == 3) || (form == 4))) && (decide (size ≥ ((12 + ((4 * ((if (form == 3) then 5 else 7) : Nat)) % 2 ^ 32)) % 2 ^ 32)))))).toNat : Int)

/-- profile_place() -/
def profilePlace (any : Any) (s : State) (v : Nat) (n : Nat) : Nat :=
  ((v * ((n + (2 ^ 32 - 1)) % 2 ^ 32)) % 2 ^ 32)

/-- profile_sum() -/
def profileSum (any : Any) (s : State) (a : Nat) (b : Nat) (part : Nat) : Nat :=
  ((((a * ((255 + (2 ^ 32 - part)) % 2 ^ 32)) % 2 ^ 32) + ((b * part) % 2 ^ 32)) % 2 ^ 32)

end Kotsubu.Spec.Profile.Followed
