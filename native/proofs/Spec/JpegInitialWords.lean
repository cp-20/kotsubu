import Spec.JpegInitialCode
import Spec.JpegCheckedAC

/-! # Physical AC lists in initial JPEG scans

For each listed coefficient, check either its ordinary SIMD word
or the actual replacement interval. Combine these observations in
place order, with all the full runs of zeros accounted for. -/

namespace Kotsubu.Spec.Jpeg.InitialWords
open InitialCode Sparse

inductive Observed (low gap : Nat) (v : Int) (xs : List Nat) : Prop where
  | plain (directly : flagged gap v = false)
      (stored : xs = [direct gap (shifted low (InitialCode.byte v))])
  | joined {a b : Nat} (marked : flagged gap v = true)
      (stored : CheckedAC.Interval 8 0 gap a b (shifted low (fetch v)) xs)

theorem single {low gap : Nat} {v : Int} {xs : List Nat} (h : Observed low gap v xs) :
    xs = InitialSlots.pieces gap (shifted low v) := by
  cases h with
  | plain directly stored => rw [stored, unmarked low directly]
  | joined marked stored =>
    rw [fetched] at stored
    exact (CheckedAC.exactWords (mode := 1) stored (.inl rfl) rfl).symm

def levels (low : Nat) : Levels → Levels
  | [] => []
  | (i, v) :: xs => (i, shifted low v) :: levels low xs

inductive Sequence (low : Nat) : Nat → Levels → List (List Nat) → Prop where
  | nil (k : Nat) : Sequence low k [] []
  | more {k i v xs ws rest} (one : Observed low (i - k) v ws)
      (tail : Sequence low (i + 1) xs rest) :
      Sequence low k ((i, v) :: xs) (ws :: rest)

theorem slots {low k xs ws} (h : Sequence low k xs ws) :
    ws.length = xs.length ∧ (levels low xs).length = xs.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | more _ _ ih => simp only [levels, List.length_cons, ih.1, ih.2, and_self]

theorem interval {low k xs ws} (h : Sequence low k xs ws) :
    ws.flatten = (BandProgram.inputs 1 0 (code k (levels low xs))).map (TokenBuffer.value 1) := by
  induction h with
  | nil => rfl
  | more one _ ih =>
    rw [List.flatten_cons, single one, ih, levels, code]
    simp only [InitialSlots.pieces, BandProgram.inputs, List.flatMap_append, List.map_append]

theorem physical {low k xs ws} (h : Sequence low k xs ws) (records : List Nat)
    (marked : Nat → Bool) (atSlot : Nat) :
    (ACJoined.expand records atSlot (InitialSlots.slots marked k (levels low xs))).flatten =
      ws.flatten := by
  rw [InitialSlots.together, interval h]
/-- info: 'Kotsubu.Spec.Jpeg.InitialWords.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.InitialWords.slots' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms slots

/-- info: 'Kotsubu.Spec.Jpeg.InitialWords.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interval

/-- info: 'Kotsubu.Spec.Jpeg.InitialWords.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms physical

end Kotsubu.Spec.Jpeg.InitialWords
