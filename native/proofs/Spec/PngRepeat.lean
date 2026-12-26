import Spec.PngRing

/-! # When a complete PNG row can be delivered again -/

namespace Kotsubu.Spec.Png.Places

/-- A fact about the first bytes that each byte carries on -/
theorem by_byte (f : File → UInt8 → File) (data : File) (state : Nat → File → Prop)
    (initial : state 0 .empty)
    (step : ∀ (i : Nat) (inside : i < data.size) (row : File), state i row → state (i + 1) (f row data[i])) :
    state data.size (data.foldl f .empty) := by
  have run (n i : Nat) (enough : i + n = data.size) (row : File) (ok : state i row) :
      state data.size (ByteArray.foldlM.loop (m := Id) (fun a b => pure (f a b)) data data.size
        (Nat.le_refl _) n i row) := by
    induction n generalizing i row with
    | zero =>
      simp only [Nat.add_zero] at enough
      subst i
      rw [ByteArray.foldlM.loop.eq_1, dite_eq_right (by omega)]
      exact ok
    | succ n ih =>
      have inside : i < data.size := by omega
      rw [ByteArray.foldlM.loop.eq_1, dite_eq_left inside]
      exact ih (i + 1) (by omega) _ (step i inside row ok)
  simp only [ByteArray.foldl, ByteArray.foldlM, dite_eq_left (Nat.le_refl _), Nat.sub_zero]
  exact run data.size 0 (by omega) _ initial

theorem restored_size (filter step : Nat) (data above : File) :
    (unfilter filter step data above).size = data.size := by
  unfold unfilter
  refine by_byte _ data (fun i row => row.size = i) rfl ?_
  intro i _ row ok
  simp [ok]

/-- Neither None nor Sub uses a byte above. Equal filters and payloads
    therefore give equal rows even if the previous rows differ. -/
theorem reused (filter step : Nat) (data above last : File) (independent : filter ≤ 1) :
    unfilter filter step data above = unfilter filter step data last := by
  rcases (show filter = 0 ∨ filter = 1 by omega) with rfl | rfl <;> rfl

/-- Up with a completely zero payload restores the previous row. -/
theorem up_zero (step : Nat) (above : File) :
    unfilter 2 step ⟨.replicate above.size 0⟩ above = above := by
  let first (i : Nat) : File := ⟨(above.data.toList.take i).toArray⟩
  let zeros : File := ⟨.replicate above.size 0⟩
  have size : zeros.size = above.size := Array.size_replicate
  have done : first zeros.size = above := by
    rw [size]
    apply ByteArray.ext
    change (above.data.toList.take above.size).toArray = above.data
    rw [List.take_of_length_le (by simp), Array.toArray_toList]
  have run := by_byte (fun row x => row.push (x.toNat + (above.get! row.size).toNat).toUInt8)
    zeros (fun i row => row = first i) rfl
  refine Eq.trans ?_ done
  exact run (by
    intro i hi row eq
    subst row
    have h : i < above.size := by omega
    have before : (first i).size = i := by
      change (above.data.toList.take i).toArray.size = i
      rw [List.size_toArray, List.length_take, Nat.min_eq_left (by simpa using Nat.le_of_lt h)]
    have byte : zeros[i] = 0 := by simp [zeros, ByteArray.getElem_eq_getElem_data]
    rw [before, byte, ReadFacts.get_at h]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [first, List.take_succ_eq_append_getElem (by simpa using h : i < above.data.toList.length),
      ByteArray.getElem_eq_getElem_data])

/-- The two successful comparisons in repeats, with the filter and data
    of the preceding row. They justify both keeping the top line for the
    next predictor and delivering its color conversion once more. -/
theorem repeat_result (step filter prior : Nat) (bytes last saved : File)
    (size : bytes.size = last.size)
    (same : (filter = 2 ∧ bytes = ⟨.replicate bytes.size 0⟩) ∨
      (filter ≤ 1 ∧ filter = prior ∧ bytes = last)) :
    let above := unfilter prior step last saved
    unfilter filter step bytes above = above := by
  rcases same with ⟨rfl, zero⟩ | ⟨independent, rfl, rfl⟩
  · have eq : bytes = ⟨.replicate (unfilter prior step last saved).size 0⟩ := by
      rw [restored_size, ← size]; exact zero
    dsimp only
    rw [eq, up_zero]
  · exact reused _ _ _ _ _ independent

/-- info: 'Kotsubu.Spec.Png.Places.up_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms up_zero
/-- info: 'Kotsubu.Spec.Png.Places.repeat_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms repeat_result

end Kotsubu.Spec.Png.Places
