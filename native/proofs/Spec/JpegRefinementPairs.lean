import Spec.JpegRefinementMatch

/-! # Matching the source and slot lists of a refinement batch

A matching list has exactly one description per source square.
That description identifies the same sign count and last-place
flag. Its sequence of physical slots therefore has the same
length as the number of owned entries of the compacted array. -/

namespace Kotsubu.Spec.Jpeg.RefinementPairs
open RefinementMatch RefinementSuffix RefinementFold RefinementList

inductive Pairs (scan : Scan) : List Source → List Square → Prop
  | nil : Pairs scan [] []
  | cons {a x src dst} (here : matchesSquare scan a x) (later : Pairs scan src dst) :
      Pairs scan (a :: src) (x :: dst)

def levels (scan : Scan) (src : List Source) := src.flatMap fun a => entries scan a.q

def notes (scan : Scan) (src : List Source) := src.map fun a => RefinementSigns.note scan a.q

variable {scan : Scan} {src : List Source} {dst : List Square}

theorem existsList (ac : ACBytes.later scan) (src : List Source) : ∃ dst, Pairs scan src dst := by
  induction src with
  | nil => exact ⟨[], .nil⟩
  | cons a src ih =>
    obtain ⟨dst, tail⟩ := ih
    obtain ⟨x, same⟩ := existsSquare ac a
    exact ⟨x :: dst, .cons same tail⟩

theorem size (same : Pairs scan src dst) : dst.length = src.length := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem active (ac : ACBytes.later scan) (same : Pairs scan src dst) :
    ∀ x ∈ dst, live scan x := by
  induction same with
  | nil => simp
  | cons first _ ih => exact List.forall_mem_cons.mpr ⟨valid ac first, ih⟩

theorem described (order : ACTarget.band scan) (same : Pairs scan src dst) :
    dst.map describe = notes scan src := by
  induction same with
  | nil => rfl
  | cons first _ ih => rw [List.map_cons, block order first, ih]; rfl

theorem capacity (ac : ACBytes.later scan) (src : List Source) :
    (levels scan src).length ≤ 64 * src.length := by
  induction src with
  | nil => simp [levels]
  | cons a src ih =>
    have bound := space ac a.q
    change (entries scan a.q ++ levels scan src).length ≤ _
    rw [List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem count (order : ACTarget.band scan) (src : List Source) :
    owned (levels scan src) = ACNotes.count (notes scan src) := by
  induction src with
  | nil => rfl
  | cons a src ih =>
    change owned (entries scan a.q ++ levels scan src) =
      ACNotes.count (RefinementSigns.note scan a.q :: notes scan src)
    rw [ACNotes.count, ← occupied order, ← ih]
    simp [owned]

theorem tail (same : Pairs scan src dst) (bs : List Bool) :
    pending (levels scan src) bs = remaining bs dst := by
  induction same generalizing bs with
  | nil => rfl
  | @cons a x src dst here _ ih =>
    change pending (entries scan a.q ++ levels scan src) bs = _
    rw [show pending (entries scan a.q ++ levels scan src) bs =
          pending (levels scan src) (pending (entries scan a.q) bs) by simp [pending],
      bits here, ih, remaining]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.existsList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms existsList

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.size' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.described' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms described

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms capacity

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPairs.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail

end Kotsubu.Spec.Jpeg.RefinementPairs
