import Spec.JpegRefinementStored

/-! # Concatenating physical refinement calls

The saved rows at each call are checked with that call's own
incoming count. Records for later batches are selected by the
actual second return value. After the last batch the writer
closes once, even when a preceding call already flushed. -/

namespace Kotsubu.Spec.Jpeg.RefinementCalls
open RefinementStored

def observed (scan : Scan) : Nat → List Call → Prop
  | _, [] => True
  | n, c :: cs => recorded scan n c ∧ observed scan (words scan n c).2 cs

def actual (scan : Scan) : Nat → List Call → List Nat
  | n, [] => RefinementClose.raw n
  | n, c :: cs => (words scan n c).1 ++ actual scan (words scan n c).2 cs

def packed (scan : Scan) (cs : List Call) :=
  (actual scan 0 cs).flatMap (TokenBuffer.put 2)

variable {s : HeaderNames.Scan} {scan : Scan} {cs : List Call} {n : Nat}

attribute [local irreducible] RefinementClose.raw recorded words RefinementPayload.output

theorem checked (ac : ACBytes.later scan) (h : observed scan n cs) :
    ∀ p ∈ cs.map Call.packet, RefinementPayload.checked scan p := by
  induction cs generalizing n with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨RefinementStored.checked ac h.1, ih h.2⟩

theorem equal (ac : ACBytes.later scan) (h : observed scan n cs) :
    actual scan n cs = RefinementVector.written scan n (cs.map Call.packet) := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [actual, List.map_cons, RefinementVector.written, ih h.2, exactWords ac h.1]

theorem bytes (ac : ACBytes.later scan) (h : observed scan 0 cs) :
    packed scan cs = RefinementDirectory.packed scan (cs.map Call.packet) := by
  rw [packed, equal ac h, RefinementDirectory.packed]

theorem split (scan : Scan) (n : Nat) (c : Call) (cs : List Call) :
    let got := words scan n c
    (actual scan n (c :: cs)).drop got.1.length = actual scan got.2 cs := by
  dsimp only
  rw [actual, List.drop_left]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCalls.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCalls.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCalls.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCalls.split' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms split

end Kotsubu.Spec.Jpeg.RefinementCalls
