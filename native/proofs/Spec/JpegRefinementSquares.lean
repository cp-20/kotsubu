import Spec.JpegRefinementSigns
import Spec.JpegRefinementDigits

/-! # All quiet squares of a refinement run

There is no supplied path or array of updated levels. Both are
computed from the source coefficients. A zero sign count in
the sequence of notes suffices for every square in the run. -/

namespace Kotsubu.Spec.Jpeg.RefinementSquares
open RefinementSource RefinementSigns

abbrev Levels := Nat → Int

def blocks (scan : Scan) (qs : List Levels) := qs.map (block scan)

def result (scan : Scan) (qs : List Levels) := qs.map fun q => ACSource.array scan q scan.low

def quiet (scan : Scan) (qs : List Levels) := RefinementOwner.quiet (qs.map (note scan))

variable {scan : Scan} {qs : List Levels}

attribute [local irreducible] ACSource.array ACMany.updated ACMany.valid Dense.array

theorem count (scan : Scan) (qs : List Levels) : (blocks scan qs).length = qs.length := by
  simp [blocks]

theorem valid (order : ACTarget.band scan) (no : quiet scan qs) :
    ∀ b ∈ blocks scan qs, ACMany.valid scan b := by
  intro b inside
  obtain ⟨q, member, rfl⟩ := List.mem_map.mp inside
  exact RefinementSource.ready order (sequence.mp no q member)

theorem corrections (order : ACTarget.band scan) (qs : List Levels) :
    ACMany.corrections (blocks scan qs) = qs.flatMap (RefinementDigits.square scan) :=
  RefinementDigits.many order qs

theorem updated (order : ACTarget.band scan) (no : quiet scan qs) :
    (blocks scan qs).map (ACMany.updated scan) = result scan qs := by
  rw [blocks, List.map_map, result]
  exact List.map_congr_left fun q member => restored order (sequence.mp no q member)

theorem last (low : scan.low = 0) (qs : List Levels) :
    result scan qs = qs.map Dense.array := by
  rw [result]
  apply List.map_congr_left
  intro q _
  rw [low, ACSource.full]

theorem previous (scan : Scan) (qs : List Levels) :
    (blocks scan qs).map ACMany.Block.levels =
      qs.map fun q => ACSource.array scan q (scan.low + 1) := by
  rw [blocks, List.map_map]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.corrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrections

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms updated

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSquares.previous' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms previous

end Kotsubu.Spec.Jpeg.RefinementSquares
