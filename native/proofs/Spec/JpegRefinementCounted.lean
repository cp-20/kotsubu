import Spec.JpegRefinementCalls
import Spec.JpegPhysicalCounts

/-! # The entries counted by the physical refinement writer

All table observations here concern the integer words returned
by the writer. The input list is reconstructed from the source
squares. Every occurrence selects its one slot, every slot is
needed, and that slot together with the word's low bits recovers
the original request and the plain field. -/

namespace Kotsubu.Spec.Jpeg.RefinementCounted
open RefinementStored RefinementCalls RefinementDirectory

def intended (s : HeaderNames.Scan) (scan : Scan) (cs : List Call) :=
  RefinementVector.fields s scan [] (cs.map Call.packet)

structure Measured (s : HeaderNames.Scan) (scan : Scan) (cs : List Call) : Prop where
  mode : s.mode = 2
  ac : ACBytes.later scan
  observed : RefinementCalls.observed scan 0 cs
  totals : PhysicalCounts.Measured s (actual scan 0 cs)

variable {s : HeaderNames.Scan} {scan : Scan} {cs : List Call} {i x j : Nat}

theorem issued (h : Measured s scan cs) :
    actual scan 0 cs = (intended s scan cs).map (TokenBuffer.value s.mode) ∧
      Events.fits s.mode (intended s scan cs) := by
  rw [equal h.ac h.observed]
  exact RefinementVector.scanWords h.mode h.ac (RefinementCalls.checked h.ac h.observed)

theorem registered (h : Measured s scan cs) (used : x ∈ actual scan 0 cs) :
    ∃ j, slot s x j ∧ Kinds.says s.mode (PhysicalSlot.high 2 x) (s.value j) ∧
      ∀ k, slot s x k → k = j := by
  obtain ⟨same, good⟩ := issued h
  obtain ⟨j, bound, kind, says, only⟩ := PhysicalCounts.unique h.totals good same used
  rw [← h.mode]
  exact ⟨j, by unfold slot; rw [← h.mode]; exact ⟨bound, kind⟩, says, by
    intro k point
    unfold slot at point
    rw [← h.mode] at point
    exact only k point.1 point.2⟩

theorem needed (h : Measured s scan cs) (inside : j < s.n) :
    ∃ x ∈ actual scan 0 cs, slot s x j := by
  obtain ⟨x, member, kind⟩ := PhysicalCounts.used h.totals inside
  refine ⟨x, member, inside, ?_⟩
  rw [← h.mode, kind]

theorem sent (h : Measured s scan cs) (tables : Construction.passes s) :
    Sent s scan (cs.map Call.packet) :=
  ⟨h.mode, h.ac, RefinementCalls.checked h.ac h.observed,
    PhysicalCounts.header h.totals tables (issued h).2 (issued h).1⟩

attribute [local irreducible] actual RefinementVector.written PhysicalInverse.recover
  RefinementCalls.packed RefinementDirectory.packed

theorem recover (h : Measured s scan cs) (tables : Construction.passes s) (tail : List UInt8) :
    PhysicalInverse.recover s (RefinementCalls.packed scan cs) tail = (intended s scan cs).map some := by
  rw [RefinementCalls.bytes h.ac h.observed]
  exact RefinementDirectory.recover (sent h tables) tail

theorem valueAt (h : Measured s scan cs) (tables : Construction.passes s)
    (here : (actual scan 0 cs)[i]? = some x) (use : slot s x j) :
    let t := value s x j
    (intended s scan cs)[i]? = some t ∧ Entries.issued s (s.item t) ∧
      Passes.load s.bits s.mode x = Issued.word s.output (s.item t) := by
  rw [equal h.ac h.observed] at here
  exact RefinementDirectory.issued (sent h tables) here use
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms issued

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms registered

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms needed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recover

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCounted.valueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valueAt

end Kotsubu.Spec.Jpeg.RefinementCounted
