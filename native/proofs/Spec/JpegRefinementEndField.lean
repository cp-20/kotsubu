import Spec.JpegRefinementTrace

/-! # The end field in the expanded refinement slot list

The raw fields of a canonical slot are the packed correction
digits preceding its new sign. Applying all run records to
that slot and then selecting it by index must produce the
same words as issuing the corresponding end from the scan.
The array-to-mask observation is separate from this result. -/

namespace Kotsubu.Spec.Jpeg.RefinementEndField
open ACNotes ACCorrections

def records (run : Nat) (xs : List Block) := ACRecord.notes (beginAt run) xs

def field (s : State) (v : ACRunUpdate.Cell) (bs : List Bool) :=
  RefineEnd.words 2 (choice s v.odd) bs

variable {run : Nat} {left right : List Block} {b : Block}
  {v : ACRunUpdate.Cell} {bs : List Bool} {s : State}

theorem value (start : run ≤ 32735) (has : 0 < b.signs)
    (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ x ∈ left ++ b :: right, x.signs ≤ 63) (ok : consistent v bs) :
    let t := walk (beginAt run) left
    ACJoined.write (records run (left ++ b :: right)) t.index (.refinement v (raw bs)) =
      (field t v bs).map (TokenBuffer.value 2) := by
  have size : left.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ x ∈ left, x.signs ≤ 63 := fun x h => fit x (by simp [h])
  have bound := (room size prior start has).2.1
  have changed := ACUpdates.agrees (ACRunUpdate.change 2) v run left b right has few fit start
  have found := (ACRecord.lookup run left b has right few fit start).2
  dsimp only at changed found ⊢
  rw [ACJoined.write, ACRebuild.rebuilt, records]
  dsimp only
  rw [changed, found]
  exact selected ok bound

theorem encoded (valid : ACNotes.ok s) (bound : s.pending ≤ 32767) (ok : consistent v bs) :
    Events.fits 2 (field s v bs) := by
  obtain ⟨packed, _, many⟩ := ACRebuild.decided valid ok bound
  unfold field
  cases h : choice s v.odd with
  | covered => exact CorrectionString.fits _ _
  | packed =>
    exact RefineWords.lastFits (CorrectionString.value _).1
      (by rw [CorrectionString.size]; exact (packed h).2)
  | run n =>
    obtain ⟨_, pos, short⟩ := many n h
    exact Events.append (Events.run_fits (.inr rfl) pos short) (CorrectionString.fits _ _)

theorem absent (valid : ACNotes.ok s) (bound : s.pending ≤ 32767) (ok : consistent v bs)
    (none : s.pending = 0) (clear : bs = []) : field s v bs = [] := by
  rw [field, (ACRebuild.decided valid ok bound).2.1.mpr none, clear, RefineEnd.words]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.RefinementEndField.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEndField.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEndField.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms absent

end Kotsubu.Spec.Jpeg.RefinementEndField
