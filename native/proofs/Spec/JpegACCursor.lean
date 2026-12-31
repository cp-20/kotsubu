import Spec.JpegACRank

/-! # Reusing the cursor into the masks of a JPEG refinement scan

The cursor counts only whole words to its left. An empty word
is always passed. The last word stays in place, even when the
requested rank is absent. A valid request can never need that
fallback. A further request can start at the saved word. -/

namespace Kotsubu.Spec.Jpeg.ACCursor
open ACRank

structure Cursor where
  word : Nat
  base : Nat

def first : Cursor := ⟨0, 0⟩

def ready (own : Mask) (k : Nat) (c : Cursor) :=
  c.base = rank own (16 * c.word) ∧ c.base ≤ k

def count (own : Mask) (c : Cursor) := population own (16 * c.word) 16

def advance (own : Mask) (c : Cursor) : Cursor := ⟨c.word + 1, c.base + count own c⟩

def walk (own : Mask) (k : Nat) : Nat → Cursor → Cursor
  | 0, c => c
  | left + 1, c =>
    if c.base + count own c ≤ k then walk own k left (advance own c) else c

def index (own : Mask) (k : Nat) (c : Cursor) :=
  if k < c.base + count own c then select own 16 (16 * c.word) (k - c.base)
  else 16 * c.word

theorem start (own : Mask) (k : Nat) : ready own k first := by simp [ready, first, rank]

theorem boundary {own k c} (h : ready own k c) :
    c.base + count own c = rank own (16 * (c.word + 1)) := by
  rw [Nat.mul_succ, portions, ← h.1]
  rfl

theorem advanced {own k c} (h : ready own k c) (passed : c.base + count own c ≤ k) :
    ready own k (advance own c) :=
  ⟨boundary h, passed⟩

theorem stopped {own k c} (left : Nat) (h : ready own k c)
    (hit : k < rank own (16 * (c.word + left + 1))) :
    let d := walk own k left c
    c.word ≤ d.word ∧ d.word ≤ c.word + left ∧ ready own k d ∧ k < d.base + count own d := by
  induction left generalizing c with
  | zero =>
    simp only [walk, Nat.add_zero] at *
    exact ⟨Nat.le_refl _, Nat.le_refl _, h, by rw [boundary h]; exact hit⟩
  | succ n ih =>
    dsimp only [walk]
    split
    next skip =>
      have size : (advance own c).word = c.word + 1 := rfl
      obtain ⟨lo, hi, valid, here⟩ := ih (advanced h skip) (by
        rw [size, show c.word + 1 + n = c.word + (n + 1) by omega]
        exact hit)
      exact ⟨by omega, by omega, valid, here⟩
    next stay => exact ⟨Nat.le_refl _, by omega, h, by omega⟩

theorem correct {own k c} (left : Nat) (h : ready own k c)
    (hit : k < rank own (16 * (c.word + left + 1))) :
    let d := walk own k left c
    let i := index own k d
    16 * d.word ≤ i ∧ i < 16 * (d.word + 1) ∧ own i = true ∧ rank own i = k := by
  obtain ⟨_, _, valid, here⟩ := stopped left h hit
  let d := walk own k left c
  change 16 * d.word ≤ index own k d ∧ index own k d < 16 * (d.word + 1) ∧
    own (index own k d) = true ∧ rank own (index own k d) = k
  have base : d.base = rank own (16 * d.word) := valid.1
  have le : d.base ≤ k := valid.2
  have exactRank : rank own (16 * d.word) + (k - d.base) = k := by omega
  have fits : rank own (16 * d.word) + (k - d.base) < rank own (16 * d.word + 16) := by
    rw [exactRank, ← Nat.mul_succ, ← boundary valid]
    exact here
  rw [index, ite_eq_left here, Nat.mul_succ]
  obtain ⟨lo, hi, set, atRank⟩ := found own 16 (16 * d.word) (k - d.base) fits
  exact ⟨lo, hi, set, atRank.trans exactRank⟩

theorem reuse {own k nextRank c} (left : Nat) (h : ready own k c)
    (hit : k < rank own (16 * (c.word + left + 1))) (later : k ≤ nextRank) :
    ready own nextRank (walk own k left c) := by
  have valid := (stopped left h hit).2.2.1
  exact ⟨valid.1, Nat.le_trans valid.2 later⟩

theorem lookup {own : Mask} {i : Nat} (yes : own i = true) (small : i < 2048) :
    index own (rank own i) (walk own (rank own i) 127 first) = i := by
  obtain ⟨_, _, bit, value⟩ := correct 127 (start own (rank own i)) (different yes small)
  exact unique bit yes value

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.start' depends on axioms: [propext] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.boundary' depends on axioms: [propext] -/
#guard_msgs in #print axioms boundary

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.advanced' depends on axioms: [propext] -/
#guard_msgs in #print axioms advanced

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stopped

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms correct

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reuse

/-- info: 'Kotsubu.Spec.Jpeg.ACCursor.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup

end Kotsubu.Spec.Jpeg.ACCursor
