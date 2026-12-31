import Spec.JpegRefinementExpansion
import Spec.JpegRefinementTrace

/-! # Full token vector of one JPEG refinement batch

This includes a forced close, all internal end records and
sign slots, and any correction words emitted on leaving the
batch. The second component is the number of squares carried
into the next batch. -/

namespace Kotsubu.Spec.Jpeg.RefinementPayload
open RefinementCall

structure Packet where
  call : Batch
  squares : List RefinementList.Square

def checked (scan : Scan) (p : Packet) :=
  seen scan p.call ∧ RefinementPairs.Pairs scan p.call.src p.squares ∧
    RefinementInside.checked scan [] p.call.src

def output (scan : Scan) (n : Nat) (p : Packet) :=
  let pieces := RefinementExpansion.all (input n) p.squares
  let last := RefinementDrain.sent scan p.call.src (input n) p.call.stored
  (RefinementReserve.raw n ++ pieces ++ last.1, last.2)

def inputs (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (p : Packet) :=
  RefinementClose.words s.mode (RefinementReserve.emit old) ++
    RefinementInside.inputs scan (ACNotes.beginAt (RefinementReserve.keep old).length) [] p.call.src ++
    RefinementContinue.words s.mode (ending s scan old p.call)

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {p : Packet}

theorem internal (mode : s.mode = 2) (ac : ACBytes.later scan)
    (old : List ACMany.Block) (h : checked scan p) :
    RefinementExpansion.all (input old.length) p.squares =
      (RefinementInside.inputs scan (ACNotes.beginAt (RefinementReserve.keep old).length) []
        p.call.src).map (TokenBuffer.value s.mode) := by
  rw [count, mode]
  exact RefinementExpansion.batch ac (RefinementReserve.room old) h.2.1 h.2.2 h.1.1.1

attribute [local irreducible] RefinementExpansion.all RefinementDrain.sent
  RefinementReserve.raw RefinementInside.inputs RefinementContinue.words RefinementClose.words

theorem packet (mode : s.mode = 2) (ac : ACBytes.later scan)
    (ok : safe scan old) (h : checked scan p) :
    output scan old.length p =
      ((inputs s scan old p).map (TokenBuffer.value s.mode), (next s scan old p.call).length) := by
  unfold output inputs
  rw [List.map_append, List.map_append, step mode ac ok h.1, internal mode ac old h,
    RefinementTrace.close mode ok]
  rfl

theorem ready (s : HeaderNames.Scan) (ac : ACBytes.later scan)
    (ok : safe scan old) (h : checked scan p) : safe scan (next s scan old p.call) :=
  after s ac ok h.1
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPayload.internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms internal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPayload.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packet

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPayload.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

end Kotsubu.Spec.Jpeg.RefinementPayload
