import Spec.JpegKindsFollowed

/-! # The kinds of JPEG tokens

The same mask walk enumerates the kinds of every scan. A kind
names a table, a symbol in that table and the length of the first
field. Raw fields use table 4, which has no prefix. -/

namespace Kotsubu.Spec.Jpeg.Kinds
open KindsFollowed

/-- The postcondition of meaning_of, translated from KIND_MATCH. -/
def says (scan k : Nat) (m : Meaning) : Prop :=
  jpegKindMatch default default k scan m = 1

/-- KIND_SEEN when the last mask is empty, and KIND_ENTRY for
    every slot. The choice of the slot to inspect is independent
    of the choice of kind. A place of -1 records absence. -/
def enumerated (scan n : Nat) (count kind : Nat → Nat) (value : Nat → Meaning) : Prop :=
  ∀ k, k < 512 → ∃ place : Int,
    (if count k ≠ 0 then 0 ≤ place ∧ place.toNat < n ∧ kind place.toNat = k else place = -1) ∧
    ∀ i, i < n → kind i < 512 ∧ says scan (kind i) (value i) ∧ (kind i = k → place = i)

/-- Exactly one entry for each occurring kind, and no entry for
    any unused kind. Equality of symbols alone would be too weak:
    two kinds can use the same symbol with different field lengths. -/
theorem lookup {scan n : Nat} {count kind : Nat → Nat} {value : Nat → Meaning}
    (listed : enumerated scan n count kind value) (k : Nat) (small : k < 512) :
    (count k ≠ 0 → ∃ i, i < n ∧ kind i = k ∧ says scan k (value i) ∧
      ∀ j, j < n → kind j = k → j = i) ∧
    (count k = 0 → ∀ i, i < n → kind i ≠ k) := by
  obtain ⟨p, seen, entry⟩ := listed k small
  constructor
  · intro used
    simp [used] at seen
    obtain ⟨_, inRange, same⟩ := seen
    refine ⟨p.toNat, inRange, same, ?_, ?_⟩
    · rw [← same]
      exact (entry _ inRange).2.1
    · intro j hj h
      have := (entry j hj).2.2 h
      omega
  · intro empty i hi same
    simp [empty] at seen
    have := (entry i hi).2.2 same
    omega

theorem used {scan n : Nat} {count kind : Nat → Nat} {value : Nat → Meaning}
    (listed : enumerated scan n count kind value) (i : Nat) (inRange : i < n) :
    kind i < 512 ∧ 0 < count (kind i) ∧ says scan (kind i) (value i) := by
  obtain ⟨_, _, entry⟩ := listed 0 (by decide)
  obtain ⟨small, ok, _⟩ := entry _ inRange
  refine ⟨small, Nat.pos_of_ne_zero ?_, ok⟩
  intro none
  exact (lookup listed _ small).2 none _ inRange rfl

@[simp] private theorem match_value (b : Bool) : (b.toNat : Int) = 1 ↔ b = true := by
  cases b <;> decide

def means (scan k table symbol plain : Nat) : Prop :=
  ∀ m : Meaning, says scan k m ↔ m = ⟨table, symbol, plain⟩

/-- A table bit and two four-bit fields. In a DC-only scan the
    table bit sits just above the field for the magnitude. -/
def token (side high low : Nat) := side * 256 + 16 * high + low

private theorem fields (s h l : Nat) (hi : h < 16) (lo : l < 16) :
    token s h l / 256 = s ∧ token s h l / 16 % 16 = h ∧ token s h l % 16 = l := by
  unfold token
  omega

theorem dc (side width : Nat) (table : side < 2) (limit : width ≤ 11) :
    means 0 (side * 16 + width) side width width := by
  rintro ⟨c, s, n⟩
  have top : (side * 16 + width) / 16 % 16 % 2 = side := by omega
  have low : (side * 16 + width) % 16 = width := by omega
  simp [says, jpegKindMatch, top, low, and_assoc]

/-- A sequential DC symbol carries at most seven plain bits.
    The rest is in a raw token. -/
theorem sequential_dc (side width : Nat) (limit : width ≤ 11) :
    means 3 (token side width 11) side width (min width 7) := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side width 11 (by omega) (by decide)
  simp [says, jpegKindMatch, set, top, low, and_assoc, Nat.min_def]

theorem first_ac (side zeros width : Nat) (table : side < 2) (gap : zeros < 16)
    (pos : 0 < width) (limit : width ≤ 10) :
    means 1 (token side zeros width) (2 + side) (16 * zeros + width) (min width 8) := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side zeros width gap (by omega)
  simp [says, jpegKindMatch, set, top, low, and_assoc, Nat.min_def, Nat.ne_of_gt pos,
    show width ≠ 15 by omega]
  omega

theorem sequential_ac (side zeros width : Nat) (table : side < 2) (gap : zeros < 16)
    (pos : 0 < width) (limit : width ≤ 10) :
    means 3 (token side zeros width) (2 + side) (16 * zeros + width) (min width 7) := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side zeros width gap (by omega)
  simp [says, jpegKindMatch, set, top, low, and_assoc, Nat.min_def, Nat.ne_of_gt pos,
    show width ≠ 15 by omega, show width ≠ 11 by omega] <;> omega

/-- A refinement uses symbol width one for the sign. The remaining
    correction bits are in the same field. -/
theorem refinement (zeros extra : Nat) (gap : zeros < 16) (limit : extra ≤ 13) :
    means 2 (token 0 zeros (1 + extra)) 2 (16 * zeros + 1) (1 + extra) := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields 0 zeros (1 + extra) gap (by omega)
  have small : token 0 zeros (1 + extra) < 256 := by unfold token; omega
  simp [says, jpegKindMatch, set, top, low, and_assoc, Nat.not_le_of_gt small,
    show 1 + extra ≠ 15 by omega, show 1 + extra ≤ 16 by omega] <;> omega

theorem last_end (extra : Nat) (limit : extra ≤ 13) :
    means 2 (256 + extra) 2 0 extra := by
  rintro ⟨c, s, n⟩
  have low : (256 + extra) % 16 = extra := by omega
  simp [says, jpegKindMatch, low, and_assoc, show 256 ≤ 256 + extra by omega] <;> omega

theorem raw (scan size : Nat) (which : scan = 1 ∨ scan = 2 ∨ scan = 3)
    (pos : 0 < size) (limit : size ≤ if scan = 1 then 8 else if scan = 2 then 16 else 7) :
    means scan (token 0 (size - 1) 15) 4 0 size := by
  have bounded : size ≤ 16 := by rcases which with rfl | rfl | rfl <;> simp at limit <;> omega
  have small : token 0 (size - 1) 15 < 256 := by unfold token; omega
  obtain ⟨_, top, low⟩ := fields 0 (size - 1) 15 (by omega) (by decide)
  rintro ⟨c, s, n⟩
  rcases which with rfl | rfl | rfl <;>
    simp [says, jpegKindMatch, low, top, and_assoc, Nat.not_le_of_gt small,
      Nat.sub_add_cancel pos] at limit ⊢ <;> split <;> omega

/-- Code 240 always denotes sixteen zeros, even in a refinement.
    An end of a progressive run uses the same low nibble but a
    shorter run and can have a suffix. -/
theorem zeros (scan side : Nat) (table : side < 2)
    (which : scan = 1 ∨ (scan = 2 ∧ side = 0) ∨ scan = 3) :
    means scan (token side 15 0) (2 + side) 240 0 := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side 15 0 (by decide) (by decide)
  rcases which with rfl | ⟨rfl, rfl⟩ | rfl <;>
    simp [says, jpegKindMatch, low, top, set, and_assoc, show ¬ 256 ≤ token 0 15 0 by decide] <;>
    omega

theorem run (scan side width : Nat) (table : side < 2) (limit : width < 15)
    (which : scan = 1 ∨ (scan = 2 ∧ side = 0)) :
    means scan (token side width 0) (2 + side) (16 * width) (min width (if scan = 1 then 8 else 16)) := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side width 0 (by omega) (by decide)
  have small : token 0 width 0 < 256 := by unfold token; omega
  rcases which with rfl | ⟨rfl, rfl⟩ <;>
    simp [says, jpegKindMatch, low, top, set, and_assoc, Nat.min_def, Nat.not_le_of_gt small,
      Nat.ne_of_lt limit] <;> omega

theorem sequential_end (side : Nat) (table : side < 2) :
    means 3 (token side 0 0) (2 + side) 0 0 := by
  rintro ⟨c, s, n⟩
  obtain ⟨set, top, low⟩ := fields side 0 0 (by decide) (by decide)
  simp [says, jpegKindMatch, low, top, set, and_assoc] <;> omega

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.dc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dc

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.sequential_dc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequential_dc

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.first_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_ac

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.sequential_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequential_ac

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refinement

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.last_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_end

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeros

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.Kinds.sequential_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequential_end

end Kotsubu.Spec.Jpeg.Kinds
