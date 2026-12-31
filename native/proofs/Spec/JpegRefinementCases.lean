import Spec.JpegRefinementNotice
import Spec.JpegACManyEnd

/-! # The three outputs at the boundary between signed squares

No blocks are pending after adjacent signs if the first square
is full. A single ordinary end holds its correction bits. For
a longer interval there is one run word, and the corrections for
all its blocks form one string without per-block padding. -/

namespace Kotsubu.Spec.Jpeg.RefinementCases
open ACRunUpdate RefinementNotice

def span (d : Batch) := RefinementOwner.length d.prior.full d.between.length

def direct (d : Batch) (v : Cell) :=
  d.prior.full = false ∧ v.odd = false ∧ d.between = []

variable {d : Batch} {v : Cell} {b : RefinementInterval.Bits}
  {bs : List Bool} {xs : List ACMany.Block}

theorem size (ok : valid d) : span d ≤ 31 := by
  have short := (count ok).1
  unfold span RefinementOwner.length
  split <;> omega

theorem empty (done : span d = 0) : d.prior.full = true ∧ d.between = [] := by
  unfold span RefinementOwner.length at done
  split at done
  · exact ⟨by assumption, List.length_eq_zero_iff.mp done⟩
  · omega

theorem bare (ok : valid d) (done : span d = 0) (seen : checked d v b []) :
    output d v b = [] := by
  obtain ⟨full, none⟩ := empty done
  rw [words ok seen, target, full, none]
  rfl

theorem packed (ok : valid d) (one : direct d v) (seen : checked d v b bs) :
    span d = 1 ∧ bs.length ≤ 13 ∧ output d v b = [v.token] := by
  obtain ⟨openEnd, unmarked, none⟩ := one
  obtain ⟨small, packed⟩ := seen.1 unmarked
  refine ⟨by simp [span, RefinementOwner.length, openEnd, none], small, ?_⟩
  rw [words ok seen, target, openEnd, unmarked, none, packed]
  rfl

theorem active (pos : 0 < span d) (many : ¬ direct d v) :
    RefinementOwner.ending d.prior.full v.odd d.between.length = .run (span d) := by
  unfold RefinementOwner.ending span RefinementOwner.length
  cases full : d.prior.full with
  | true =>
    have some : d.between.length ≠ 0 := by
      simpa [span, RefinementOwner.length, full, Nat.pos_iff_ne_zero] using pos
    simp [some]
  | false =>
    have more : v.odd = true ∨ d.between.length ≠ 0 := by
      by_cases flag : v.odd = true
      · exact .inl flag
      · exact .inr fun h => many ⟨full, by simpa using flag, List.length_eq_zero_iff.mp h⟩
    simp [show (v.odd || d.between.length != 0) = true from by simpa using more]

attribute [local irreducible] RefineEnd.words

theorem run (ok : valid d) (many : ¬ direct d v) (pos : 0 < xs.length)
    (same : xs.length = span d) (seen : checked d v b (ACMany.corrections xs)) :
    output d v b = (ACManyEnd.words 2 xs).map (TokenBuffer.value 2) := by
  rw [words ok seen, target, active (by omega) many, ← same, ACManyEnd.words,
    ACTailWords.wanted]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.bare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bare

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCases.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

end Kotsubu.Spec.Jpeg.RefinementCases
