import Spec.JpegRefinementRows

/-! # A refinement call from the actual signs and correction copies

For each square observe the low-byte counters, the direct or
replacement sign words and the replacement area of an end that
is finally marked. The directory proof can now use this output
without assuming that a correction fits or that a block's sign
words were already in their expanded form. -/

namespace Kotsubu.Spec.Jpeg.RefinementStored
open RefinementCall RefinementPayload RefinementRows

structure Call where
  packet : Packet
  rows : List RefinementRow.Row

def records (scan : Scan) (run : Nat) (b : Batch) :=
  ACRecord.notes (ACNotes.beginAt run) (RefinementPairs.notes scan b.src)

def recorded (scan : Scan) (n : Nat) (c : Call) :=
  let p := c.packet
  let b := p.call
  seen scan b ∧ RefinementMarkers.watched scan b.src b.stored.cells b.stored.count ∧
    Saved scan b.stored (records scan (input n) b) [] b.src p.squares c.rows

def internal (scan : Scan) (run : Nat) (c : Call) :=
  let b := c.packet.call
  readAll scan b.stored (records scan run b) 0 b.src c.packet.squares c.rows

def words (scan : Scan) (n : Nat) (c : Call) :=
  let b := c.packet.call
  let last := RefinementDrain.sent scan b.src (input n) b.stored
  (RefinementReserve.raw n ++ internal scan (input n) c ++ last.1, last.2)

variable {scan : Scan} {s : HeaderNames.Scan} {n : Nat} {c : Call} {old : List ACMany.Block}

theorem checked (ac : ACBytes.later scan) (h : recorded scan n c) :
    RefinementPayload.checked scan c.packet :=
  ⟨h.1, pairs h.2.2, RefinementMarkers.correct ac h.1.1 h.2.1⟩

theorem count (h : recorded scan n c) : c.rows.length = c.packet.call.src.length :=
  RefinementRows.count h.2.2

attribute [local irreducible] readAll RefinementDrain.sent RefinementReserve.raw ACJoined.expand

theorem middle (ac : ACBytes.later scan) (h : recorded scan n c) :
    internal scan (input n) c = RefinementExpansion.all (input n) c.packet.squares := by
  have got := RefinementRows.batch ac h.1.1 h.2.2
  dsimp only [internal, records, RefinementExpansion.all] at got ⊢
  rw [← RefinementPlaced.records ac (pairs h.2.2)]
  exact got

theorem exactWords (ac : ACBytes.later scan) (h : recorded scan n c) :
    words scan n c = output scan n c.packet := by
  unfold words output
  rw [middle ac h]

theorem packet (mode : s.mode = 2) (ac : ACBytes.later scan)
    (ok : safe scan old) (h : recorded scan old.length c) :
    words scan old.length c =
      ((inputs s scan old c.packet).map (TokenBuffer.value s.mode),
        (next s scan old c.packet.call).length) := by
  rw [exactWords ac h]
  exact RefinementPayload.packet mode ac ok (checked ac h)
/-- info: 'Kotsubu.Spec.Jpeg.RefinementStored.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStored.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStored.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms middle

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStored.exactWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactWords

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStored.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packet

end Kotsubu.Spec.Jpeg.RefinementStored
