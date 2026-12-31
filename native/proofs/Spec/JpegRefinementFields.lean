import Spec.JpegRefinementPayload

/-! # Field sizes and symbol shapes of a full refinement batch

A nonempty correction suffix requires a pending block. This
gives a positive count even when a sign preceded the suffix.
The entry guard leaves enough space for every count reached
in the middle of the chunk, including its final run. -/

namespace Kotsubu.Spec.Jpeg.RefinementFields
open RefinementCall RefinementPayload

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {p : Packet}

theorem close (mode : s.mode = 2) (small : old.length ≤ 32767) :
    Events.fits s.mode (RefinementClose.words s.mode old) := by
  cases old with
  | nil => simp [RefinementClose.words, Events.fits]
  | cons a as => exact Events.run_fits (.inr mode) (Nat.succ_pos _) small

theorem suffix (mode : s.mode = 2) (small : old.length ≤ 32767) :
    Events.fits s.mode (RefinementContinue.words s.mode old) := by
  rw [mode, RefinementContinue.words]
  split
  · simp [Events.fits]
  · rename_i any
    have pos : 0 < old.length := by
      cases old with
      | nil => exact False.elim (any rfl)
      | cons a as => exact Nat.succ_pos _
    exact ACManyEnd.fits pos small

theorem room (old : List ACMany.Block) (h : checked scan p) :
    (ACNotes.beginAt (RefinementReserve.keep old).length).pending + p.call.src.length ≤ 32767 := by
  change (RefinementReserve.keep old).length + p.call.src.length ≤ 32767
  exact Nat.add_le_add (RefinementReserve.room old) h.1.1.1

attribute [local irreducible] RefinementClose.words RefinementContinue.words
  RefinementInside.inputs Events.fits

theorem packet (mode : s.mode = 2) (ac : ACBytes.later scan)
    (ok : safe scan old) (h : checked scan p) :
    Events.fits s.mode (inputs s scan old p) := by
  have last : (ending s scan old p.call).length ≤ 32767 :=
    RefinementBoundary.size s ac (RefinementReserve.both ok.1).2 (RefinementReserve.room old) h.1.1.1
  have middle := RefinementInside.fits s ac (ACNotes.initial _) (room old h) h.2.2
  rw [← mode] at middle
  exact Events.append
    (Events.append (close mode (Nat.le_trans (RefinementReserve.length old) ok.2)) middle)
    (suffix mode last)
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFields.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFields.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFields.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFields.packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packet

end Kotsubu.Spec.Jpeg.RefinementFields
