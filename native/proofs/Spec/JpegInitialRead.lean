import Spec.JpegInitialWords

/-! # The level at each original AC position after an initial scan

List the nonzero coefficients that survive the point transform.
An 8-bit scan has room for every AC level below 1024. The list
writes the corresponding approximation at its own zigzag index.
Other positions keep the value in the incoming square. -/

namespace Kotsubu.Spec.Jpeg.InitialRead
open InitialCode InitialWords Sparse

def eligible (scan : Scan) : Nat → Levels → Prop
  | _, [] => True
  | k, (i, v) :: xs => k ≤ i ∧ i ≤ scan.last ∧ 2 ^ scan.low ≤ v.natAbs ∧
      v.natAbs < 1024 ∧ eligible scan (i + 1) xs

def restore (low : Nat) : Array Int → Levels → Array Int
  | image, [] => image
  | image, (i, v) :: xs =>
    restore low (image.setIfInBounds i (ACChange.approx low v)) xs

theorem survives {low : Nat} {v : Int} (has : 2 ^ low ≤ v.natAbs)
    (bound : v.natAbs < 1024) :
    shifted low v ≠ 0 ∧ (shifted low v).natAbs < 1024 ∧ Signed.width (shifted low v) + low ≤ 10 := by
  have small : low ≤ 10 := by
    apply Nat.le_of_not_gt
    intro high
    have large : 2 ^ 10 ≤ 2 ^ low := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have fit : (shifted low v).natAbs < 2 ^ (10 - low) := by
    rw [shifted, magnitude, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      Nat.sub_add_cancel small]
    exact bound
  have width := (Signed.category _ _).mpr fit
  have pos : 0 < (shifted low v).natAbs := by
    rw [shifted, magnitude]
    exact Nat.div_pos has (Nat.two_pow_pos _)
  have atMost := Nat.div_le_self v.natAbs (2 ^ low)
  have limit : (shifted low v).natAbs < 1024 := by
    rw [shifted, magnitude]
    omega
  omega

theorem allowed {scan : Scan} {k xs} (depth : 8 ≤ scan.bits) (good : eligible scan k xs) :
    allows scan k (levels scan.low xs) := by
  induction xs generalizing k with
  | nil => trivial
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    obtain ⟨lo, hi, has, small, tail⟩ := good
    obtain ⟨live, room, size⟩ := survives has small
    exact ⟨lo, hi, live, room, by omega, ih tail⟩

theorem positions (scan : Scan) (image : Array Int) (xs : Levels) :
    write scan image (levels scan.low xs) = restore scan.low image xs := by
  induction xs generalizing image with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    rw [levels, write, scaled, restore, ih]

theorem square (s : HeaderNames.Scan) {scan : Scan} {c : Cursor} {xs : Levels}
    {ws : List (List Nat)} (live : c.ends = 0) (depth : 8 ≤ scan.bits)
    (ok : eligible scan c.k xs) (seen : Sequence scan.low c.k xs ws) :
    let program := code c.k (levels scan.low xs)
    let after := BandProgram.play s scan 0 c program
    ws.flatten = (BandProgram.inputs 1 0 program).map (TokenBuffer.value 1) ∧
      after.levels = restore scan.low c.levels xs ∧ after.ends = 0 ∧ Gaps.precedes s scan 0 c program := by
  have h := written s scan 0 c _ live (allowed depth ok)
  exact ⟨interval seen, h.2.1.trans (positions _ _ _), h.2.2⟩
/-- info: 'Kotsubu.Spec.Jpeg.InitialRead.survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms survives

/-- info: 'Kotsubu.Spec.Jpeg.InitialRead.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allowed

/-- info: 'Kotsubu.Spec.Jpeg.InitialRead.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positions

/-- info: 'Kotsubu.Spec.Jpeg.InitialRead.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.InitialRead
