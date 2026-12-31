import Spec.JpegRefinementFlush
import Spec.JpegRefinementPending

/-! # The final quiet squares of a batch

A quiet suffix contributes every one of its correction digits
in order. If a previous batch has already drained its digits,
its outstanding square count still extends the incoming run.
A new sign cuts both dependencies at its own square. -/

namespace Kotsubu.Spec.Jpeg.RefinementLast
open RefinementMatch (Source)
open RefinementPairs RefinementSigns RefinementSuffix RefinementFlush

def targets (src : List Source) := src.map Source.q

def quiet (scan : Scan) (src : List Source) :=
  ∀ a ∈ src, RefinementQuiet.quiet scan a.q

def digits (scan : Scan) (src : List Source) :=
  (targets src).flatMap (RefinementDigits.square scan)

variable {scan : Scan} {src : List Source} {a : Source}

theorem list (no : quiet scan src) : RefinementSquares.quiet scan (targets src) := by
  apply sequence.mpr
  intro q member
  obtain ⟨v, h, rfl⟩ := List.mem_map.mp member
  exact no v h

theorem notesQuiet (no : quiet scan src) : RefinementOwner.quiet (notes scan src) := by
  have eq : notes scan src = (targets src).map (note scan) := by
    simp [notes, targets, Function.comp_def]
  rw [eq]
  exact list no

theorem old (order : ACTarget.band scan) (no : RefinementQuiet.quiet scan a.q) (bs : List Bool) :
    RefinementFold.pending (entries scan a.q) bs = bs ++ RefinementDigits.square scan a.q := by
  rw [carry, ite_eq_left (zero.mpr no), RefinementSource.chosen no]
  exact congrArg (bs ++ ·) (RefinementDigits.one order a.q)

theorem suffix (order : ACTarget.band scan) (no : quiet scan src) (bs : List Bool) :
    RefinementFold.pending (levels scan src) bs = bs ++ digits scan src := by
  induction src generalizing bs with
  | nil => simp [levels, digits, targets, RefinementFold.pending]
  | cons a src ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp no
    change RefinementFold.pending (entries scan a.q ++ levels scan src) bs =
      bs ++ (RefinementDigits.square scan a.q ++ digits scan src)
    rw [show RefinementFold.pending (entries scan a.q ++ levels scan src) bs =
        RefinementFold.pending (levels scan src) (RefinementFold.pending (entries scan a.q) bs) by
          simp [RefinementFold.pending], old order here, ih later, List.append_assoc]

theorem incoming (order : ACTarget.band scan) (no : quiet scan src) (before : Nat) :
    run scan src before = before + src.length ∧ bits scan src = digits scan src := by
  rw [run, RefinementPlaced.state, ACNotes.empty _ _ (notesQuiet no), bits, suffix order no]
  simp [ACNotes.beginAt, notes]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementLast.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLast.notesQuiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms notesQuiet

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLast.old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms old

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLast.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLast.incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incoming

end Kotsubu.Spec.Jpeg.RefinementLast
