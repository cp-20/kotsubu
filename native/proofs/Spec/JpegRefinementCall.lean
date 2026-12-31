import Spec.JpegRefinementReserve

/-! # One source batch with the writer's actual entry guard

Observe the compacted levels, the saved mask on a flush and
the old run on input. The guard decides whether to close it
before the call. Its remaining length is automatically safe.
After the call the retained list is bounded and has no digits. -/

namespace Kotsubu.Spec.Jpeg.RefinementCall
open RefinementMatch (Source)
open RefinementDrain RefinementCarried RefinementQueue RefinementReserve

structure Batch where
  src : List Source
  stored : Output

def seen (scan : Scan) (b : Batch) :=
  RefinementPlaced.stored scan b.src b.stored.cells b.stored.count ∧
    (flushes b.stored →
      ACTailWords.saved b.stored.cells b.stored.string b.stored.words b.stored.count)

def safe (scan : Scan) (old : List ACMany.Block) := carried scan old ∧ old.length ≤ 32767

def ending (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (b : Batch) :=
  remaining s scan (keep old) b.src

def next (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (b : Batch) :=
  RefinementContinue.later (ending s scan old b)

def input (n : Nat) := if close n then 0 else n

variable {s : HeaderNames.Scan} {scan : Scan} {b : Batch} {old : List ACMany.Block}

theorem count (old : List ACMany.Block) : input old.length = (keep old).length := by
  unfold input keep
  split <;> rfl

theorem observed (old : List ACMany.Block) (h : seen scan b) :
    RefinementContinue.saved scan (keep old) b.src b.stored :=
  ⟨h.1, room old, h.2⟩

theorem initial (scan : Scan) : safe scan [] := ⟨RefinementCarried.initial scan, by decide⟩

theorem after (s : HeaderNames.Scan) (ac : ACBytes.later scan) (ok : safe scan old) (h : seen scan b) :
    safe scan (next s scan old b) :=
  ⟨RefinementContinue.carry s ac (both ok.1).2 b.src,
   RefinementContinue.bound s ac (both ok.1).2 (observed old h)⟩

theorem step (mode : s.mode = 2) (ac : ACBytes.later scan) (ok : safe scan old) (h : seen scan b) :
    sent scan b.src (input old.length) b.stored =
      ((RefinementContinue.words s.mode (ending s scan old b)).map (TokenBuffer.value s.mode),
        (next s scan old b).length) := by
  rw [count]
  exact RefinementContinue.transition mode ac (both ok.1).2 (observed old h)

theorem chosen (s : HeaderNames.Scan) (ac : ACBytes.later scan) (ok : safe scan old) (h : seen scan b) :
    flushes b.stored ↔ ACMany.corrections (ending s scan old b) ≠ [] :=
  RefinementBoundary.selected s ac (both ok.1).2 h.1
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.count' does not depend on any axioms -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms observed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms after

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCall.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen

end Kotsubu.Spec.Jpeg.RefinementCall
