import Spec.PngRing

/-! # When a complete PNG row can be delivered again -/

namespace Kotsubu.Spec.Png.Places

private theorem by_byte (f : File → UInt8 → File) (data : File) (state : Nat → File)
    (step : ∀ (i : Nat) (inside : i < data.size), f (state i) data[i] = state (i + 1)) :
    data.foldl f (state 0) = state data.size := by
  have run (n i : Nat) (enough : i + n = data.size) :
      ByteArray.foldlM.loop (m := Id) (fun a b => pure (f a b)) data data.size
        (Nat.le_refl _) n i (state i) = state data.size := by
    induction n generalizing i with
    | zero =>
      simp only [Nat.add_zero] at enough
      subst i
      rw [ByteArray.foldlM.loop.eq_1, dite_eq_right (by omega)]
      rfl
    | succ n ih =>
      have inside : i < data.size := by omega
      rw [ByteArray.foldlM.loop.eq_1, dite_eq_left inside]
      change ByteArray.foldlM.loop (m := Id) _ _ _ _ n (i + 1) (f (state i) data[i]) = _
      rw [step]
      exact ih (i + 1) (by omega)
  simp only [ByteArray.foldl, ByteArray.foldlM, dite_eq_left (Nat.le_refl _), Nat.sub_zero]
  exact run data.size 0 (by omega)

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
    zeros first
  refine Eq.trans ?_ done
  exact run (by
    intro i hi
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

/-- info: 'Kotsubu.Spec.Png.Places.up_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms up_zero

end Kotsubu.Spec.Png.Places
