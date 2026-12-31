import Spec.JpegACCursor
import Spec.JpegACWrap

/-! # The suffix after the last JPEG slot

The mask is indexed by entries. The cursor is given a rank among
set bits. A final zero bit means there are correction bits left to
write, even when no end or sign occurs in the whole list. -/

namespace Kotsubu.Spec.Jpeg.ACTail
open ACRank

def entry (own : Mask) (k : Nat) :=
  ACCursor.index own k (ACCursor.walk own k 127 ACCursor.first)

def first (own : Mask) (n : Nat) :=
  let count := rank own n
  if count = 0 then 0 else entry own (count - 1) + 1

def remains (own : Mask) (n : Nat) := 0 < n ∧ own (n - 1) = false

theorem atRank {own : Mask} {n k : Nat} (small : n ≤ 2048) (live : k < rank own n) :
    let i := entry own k
    i < n ∧ own i = true ∧ rank own i = k := by
  have h := found own n 0 k (by simpa [rank] using live)
  dsimp only at h
  simp only [rank, Nat.zero_add] at h
  have chose := ACCursor.lookup h.2.2.1 (Nat.lt_of_lt_of_le h.2.1 small)
  rw [h.2.2.2] at chose
  unfold entry
  rw [chose]
  exact h.2

theorem last {own : Mask} {n : Nat} (small : n ≤ 2048) :
    first own n ≤ n ∧ rank own (first own n) = rank own n ∧
    (first own n = 0 ∨ own (first own n - 1) = true) := by
  unfold first
  dsimp only
  split
  next none => simp [rank, none]
  next has =>
    have h := atRank small (k := rank own n - 1) (own := own) (by omega)
    dsimp only at h
    rw [rank, h.2.1, h.2.2]
    simp only [Nat.add_sub_cancel, Bool.toNat_true]
    exact ⟨by omega, by omega, .inr h.2.1⟩

theorem clear {own : Mask} {n i : Nat} (small : n ≤ 2048)
    (low : first own n ≤ i) (high : i < n) : own i = false :=
  ACWrap.noEarlier (last small).2.1 low high

theorem test {own : Mask} {n : Nat} (small : n ≤ 2048) :
    remains own n ↔ first own n < n := by
  obtain ⟨fit, _, before⟩ := last (own := own) small
  constructor
  · rintro ⟨pos, missing⟩
    rcases before with zero | set
    · omega
    · apply Nat.lt_of_le_of_ne fit
      intro eq
      rw [eq, missing] at set
      contradiction
  · intro less
    exact ⟨by omega, clear small (by omega) (by omega)⟩

theorem suffix {own : Mask} {n : Nat} (small : n ≤ 2048) (a : Nat) :
    a = first own n ↔ a ≤ n ∧ (a = 0 ∨ own (a - 1) = true) ∧
      (∀ i, a ≤ i → i < n → own i = false) := by
  obtain ⟨fit, _, earlier⟩ := last (own := own) small
  constructor
  · rintro rfl
    exact ⟨fit, earlier, fun _ lo hi => clear small lo hi⟩
  · rintro ⟨le, hit, rest⟩
    rcases Nat.lt_trichotomy a (first own n) with low | eq | high
    · rcases earlier with zero | prev
      · omega
      · rw [rest _ (by omega) (by omega)] at prev
        contradiction
    · exact eq
    · rcases hit with zero | prev
      · omega
      · rw [clear small (own := own) (i := a - 1) (by omega) (by omega)] at prev
        contradiction
/-- info: 'Kotsubu.Spec.Jpeg.ACTail.atRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atRank

/-- info: 'Kotsubu.Spec.Jpeg.ACTail.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.ACTail.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clear

/-- info: 'Kotsubu.Spec.Jpeg.ACTail.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms test

/-- info: 'Kotsubu.Spec.Jpeg.ACTail.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

end Kotsubu.Spec.Jpeg.ACTail
