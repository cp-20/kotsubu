import Spec.JpegRefinementPrefix
import Spec.JpegRefinementCard

/-! # The first new sign in a refinement batch

Start from coefficients of the previous pending squares, the
quiet prefix, the first signed square and all later squares.
No limits on individual sign counts or flags need be assumed.
The correction string is in source order across the boundary. -/

namespace Kotsubu.Spec.Jpeg.RefinementFirst
open RefinementSquares RefinementSigns

structure Source where
  old : List Levels
  left : List Levels
  next : Levels
  right : List Levels

def waiting (d : Source) := d.old ++ d.left

def batch (d : Source) := d.left ++ d.next :: d.right

def record (scan : Scan) (d : Source) := RefinementPrefix.start scan d.old d.left d.next d.right

def valid (scan : Scan) (d : Source) :=
  d.old.length ≤ 32735 ∧ (batch d).length ≤ 32 ∧
  (∀ q ∈ waiting d, RefinementQuiet.quiet scan q) ∧ ¬ RefinementQuiet.quiet scan d.next

def observed (scan : Scan) (d : Source) (v : ACRunUpdate.Cell) (b : RefinementInterval.Bits) :=
  valid scan d ∧ RefinementLead.checked (record scan d) v b
    ((waiting d).flatMap (RefinementDigits.square scan))

variable {scan : Scan} {d : Source} {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits}

theorem blocks (scan : Scan) (d : Source) :
    RefinementLead.blocks (record scan d) = (batch d).map (note scan) := by
  simp [RefinementLead.blocks, record, RefinementPrefix.start, batch]

theorem count (scan : Scan) (d : Source) :
    RefinementLead.span (record scan d) = (waiting d).length := by
  simp [RefinementLead.span, record, RefinementPrefix.start, waiting]

theorem proper (ac : ACBytes.later scan) (ok : valid scan d) :
    RefinementLead.valid (record scan d) := by
  obtain ⟨limit, size, quiet, sign⟩ := ok
  refine ⟨limit, ?_, ?_, ?_, ?_⟩
  · rw [blocks, List.length_map]
    exact size
  · rw [blocks]
    intro x member
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp member
    exact small ac.1 ac.2.1 q
  · exact sequence.mpr fun q member => quiet q (List.mem_append_right _ member)
  · exact Nat.pos_of_ne_zero fun h => sign (zero.mp h)

theorem checked (ac : ACBytes.later scan) (seen : observed scan d v b) :
    RefinementPrefix.seen scan d.old d.left d.next d.right v b :=
  ⟨proper ac seen.1, sequence.mpr fun q h => seen.1.2.2.1 q (List.mem_append_left _ h), seen.2⟩

theorem emitted (ac : ACBytes.later scan) (seen : observed scan d v b) :
    RefinementLead.output (record scan d) v b =
      (RefineEnd.words 2 (RefinementLead.selectedEnd (waiting d).length v.odd)
        ((waiting d).flatMap (RefinementDigits.square scan))).map (TokenBuffer.value 2) := by
  rw [RefinementLead.words (proper ac seen.1) seen.2, count]

theorem immediate (ac : ACBytes.later scan) (seen : observed scan d v b) (first : waiting d = []) :
    RefinementLead.output (record scan d) v b = [] := by
  have h := RefinementPrefix.observed ac.1 (checked ac seen)
  change RefinementLeadRead.observed (record scan d) v b (RefinementSquares.blocks scan (waiting d)) at h
  rw [first, RefinementSquares.blocks, List.map_nil] at h
  exact RefinementLeadRead.silent h
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.blocks' depends on axioms: [propext] -/
#guard_msgs in #print axioms blocks

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.count' depends on axioms: [propext] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proper

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFirst.immediate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms immediate

end Kotsubu.Spec.Jpeg.RefinementFirst
