import Spec.JpegRefinementBoundary

/-! # What survives one call of the refinement writer

The physical suffix is either empty or the encoding of all
pending squares. In the former case every pending square is
carried, without unwritten digits. In the latter the writer
clears the count. Both outcomes preserve the carry invariant. -/

namespace Kotsubu.Spec.Jpeg.RefinementContinue
open RefinementMatch (Source)
open RefinementQueue RefinementDrain RefinementCarried

def saved (scan : Scan) (old : List ACMany.Block) (src : List Source) (o : Output) :=
  RefinementPlaced.stored scan src o.cells o.count ∧ old.length ≤ 32735 ∧
    (flushes o → ACTailWords.saved o.cells o.string o.words o.count)

def later (pending : List ACMany.Block) :=
  if ACMany.corrections pending = [] then pending else []

def words (m : Nat) (pending : List ACMany.Block) :=
  if ACMany.corrections pending = [] then [] else ACManyEnd.words m pending

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {src : List Source}
  {o : Output}

theorem keep (s : HeaderNames.Scan) (ac : ACBytes.later scan) (held : carried scan old)
    (seen : saved scan old src o) (no : ¬ flushes o) :
    sent scan src old.length o = ([], (remaining s scan old src).length) := by
  have found := (RefinementBoundary.found s ac.1 held src).1
  have empty : RefinementFlush.bits scan src = [] := by
    exact Classical.byContradiction fun some => no ((RefinementFlush.decision ac seen.1).mpr some)
  rw [sent, ← found.1]
  exact ACTailWords.kept (RefinementPlaced.bound ac seen.1) ((RefinementFlush.same ac seen.1).trans empty)

theorem carry (s : HeaderNames.Scan) (ac : ACBytes.later scan) (held : carried scan old)
    (src : List Source) : carried scan (later (remaining s scan old src)) := by
  unfold later
  split
  · exact ⟨(RefinementBoundary.found s ac.1 held src).2, by assumption⟩
  · exact initial scan

theorem bound (s : HeaderNames.Scan) (ac : ACBytes.later scan) (held : carried scan old)
    (seen : saved scan old src o) :
    (later (remaining s scan old src)).length ≤ 32767 := by
  unfold later
  split
  · exact RefinementBoundary.size s ac held seen.2.1 seen.1.1
  · decide

attribute [local irreducible] sent ACManyEnd.words

theorem transition (mode : s.mode = 2) (ac : ACBytes.later scan) (held : carried scan old)
    (seen : saved scan old src o) :
    let pending := remaining s scan old src
    sent scan src old.length o =
      ((words s.mode pending).map (TokenBuffer.value s.mode), (later pending).length) := by
  have test := RefinementBoundary.selected s ac held seen.1
  dsimp only [words, later]
  split
  · rename_i empty
    exact keep s ac held seen (fun yes => test.mp yes empty)
  · rename_i some
    have yes := test.mpr some
    exact emitted mode ac ⟨seen.1, seen.2.1, yes, seen.2.2 yes⟩
      (RefinementBoundary.found s ac.1 held src).1
/-- info: 'Kotsubu.Spec.Jpeg.RefinementContinue.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keep

/-- info: 'Kotsubu.Spec.Jpeg.RefinementContinue.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carry

/-- info: 'Kotsubu.Spec.Jpeg.RefinementContinue.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Kotsubu.Spec.Jpeg.RefinementContinue.transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transition

end Kotsubu.Spec.Jpeg.RefinementContinue
