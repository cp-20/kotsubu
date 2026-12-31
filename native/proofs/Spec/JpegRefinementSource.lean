import Spec.JpegRefinementQuiet

/-! # From actual coefficients to a pending refinement square

Choose the complete path from the target levels. A square with
no new sign has exactly that end path in the writer. Its input
is the previous approximation. Its output is the next one, and
at the last refinement it is the original coefficient array. -/

namespace Kotsubu.Spec.Jpeg.RefinementSource
open ACSource Refine RefinementQuiet

def length (scan : Scan) := scan.last + 1 - scan.first

def block (scan : Scan) (q : Nat → Int) : ACMany.Block :=
  ⟨scan.first, array scan q (scan.low + 1), path (cells scan q) scan.first (length scan)⟩

variable {scan : Scan} {q : Nat → Int}

attribute [local irreducible] ACSource.array Refine.walk

theorem endAt (order : ACTarget.band scan) (q : Nat → Int) :
    (block scan q).first + (block scan q).path.length = scan.last + 1 := by
  have h := order.1
  dsimp only [block]
  rw [RefinementQuiet.count, length]
  omega

theorem chosen (no : quiet scan q) (n : Nat) :
    ACTarget.layout scan q n = ACEnd.finish (block scan q).path n := by
  have w := writer (cells scan q) n scan.first (length scan) [] true (silent.mpr no)
  exact w

theorem follows (order : ACTarget.band scan) (no : quiet scan q) :
    Valid scan (initial scan q 0) (block scan q).path ∧
    ACState.Through scan.low (cells scan q) (walk scan (initial scan q 0) (block scan q).path) :=
  ACGap.walkTo (legal scan q) (ACSource.start scan q 0)
    (agrees (silent.mpr no)) order.2.1 (Nat.le_of_eq (endAt order q))

theorem ready (order : ACTarget.band scan) (no : quiet scan q) :
    ACMany.valid scan (block scan q) :=
  ⟨(follows order no).1, endAt order q⟩

theorem restored (order : ACTarget.band scan) (no : quiet scan q) :
    ACMany.updated scan (block scan q) = array scan q scan.low := by
  have bound := (position scan (initial scan q 0) (block scan q).path).1
  exact ACSource.finished (follows order no).2 (bound.trans (endAt order q))

theorem recovered (order : ACTarget.band scan) (no : quiet scan q) (last : scan.low = 0) :
    ACMany.updated scan (block scan q) = Dense.array q := by
  rw [restored order no, last, ACSource.full]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.endAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endAt

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSource.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

end Kotsubu.Spec.Jpeg.RefinementSource
