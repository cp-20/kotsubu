import Spec.Vp8lGreenCache

/-! # Packing one, two or three green cache hits

The lookup uses one-based indices to reserve slot zero for
padding. The first two fields each have eleven bits. The third
must fit in the ten bits left in the actual 32-bit word. -/

namespace Kotsubu.Spec.Vp8l.GreenLookup

def pack (a b c : Nat) := a ||| (b <<< 11) ||| (c <<< 11 <<< 11)
def places (v : Nat) := [v &&& 2047, (v >>> 11) &&& 2047, v >>> 22]
def entry (count used : Nat) := used ||| (count <<< 5)
def count (tag : Nat) := tag >>> 5
def used (tag : Nat) := tag &&& 15

theorem word (a b c : Nat) (low : a < 2048) (middle : b < 2048) (high : c < 1024) :
    pack a b c < 2 ^ 32 ∧ places (pack a b c) = [a, b, c] := by
  have pair : a ||| (b <<< 11) = b * 2048 + a := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show a < 2 ^ 11 from low), Nat.shiftLeft_eq]
  have both : b * 2048 + a < 2 ^ 22 := by omega
  have all : pack a b c = c * 4194304 + (b * 2048 + a) := by
    rw [pack, pair, Nat.or_comm, show c <<< 11 <<< 11 = c <<< 22 by simp only [Nat.shiftLeft_eq]; omega,
      ← Nat.shiftLeft_add_eq_or_of_lt both, Nat.shiftLeft_eq]
  rw [all, places, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 2047 = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  clear all pair
  simp only [List.cons.injEq, and_true]
  omega

theorem tag (n bits : Nat) (small : bits < 16) :
    count (entry n bits) = n ∧ used (entry n bits) = bits := by
  have room : bits < 2 ^ 5 := by omega
  unfold count used entry
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt room, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

inductive Packed : List Nat → Nat → Prop where
  | one {a} : 1 + a < 2048 → Packed [a] (pack (1 + a) 0 0)
  | two {a b} : 1 + a < 2048 → 1 + b < 2048 → Packed [a, b] (pack (1 + a) (1 + b) 0)
  | three {a b c} : 1 + a < 2048 → 1 + b < 2048 → 1 + c < 1024 →
      Packed [a, b, c] (pack (1 + a) (1 + b) (1 + c))

theorem slots {keys v} (p : Packed keys v) :
    v < 2 ^ 32 ∧ (places v).take keys.length = keys.map (1 + ·) ∧
      (places v).drop keys.length = List.replicate (3 - keys.length) 0 := by
  cases p with
  | one a =>
    obtain ⟨bound, eq⟩ := word _ 0 0 a (by decide) (by decide)
    exact ⟨bound, by rw [eq]; rfl, by rw [eq]; rfl⟩
  | two a b =>
    obtain ⟨bound, eq⟩ := word _ _ 0 a b (by decide)
    exact ⟨bound, by rw [eq]; rfl, by rw [eq]; rfl⟩
  | three a b c =>
    obtain ⟨bound, eq⟩ := word _ _ _ a b c
    exact ⟨bound, by rw [eq]; rfl, by rw [eq]; rfl⟩
/-- info: 'Kotsubu.Spec.Vp8l.GreenLookup.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word

/-- info: 'Kotsubu.Spec.Vp8l.GreenLookup.tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tag

/-- info: 'Kotsubu.Spec.Vp8l.GreenLookup.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slots

end Kotsubu.Spec.Vp8l.GreenLookup
