import Spec.PngStore

/-! # Bytes in the frame and values in the abstract slots

Fix one arbitrary component of one pixel. The row kernel supplies its
value. The surrounding reader is responsible for the place where it
writes that value and for preserving the other live slots. -/

namespace Kotsubu.Spec.Png.Places

/-- The guards of PNG_PROCESSED imply an ordinary product, even
    before applying the height limit of the current pass. -/
theorem batch_size {consumed lines stride : Nat} (window : consumed < 2 ^ 19)
    (strideLimit : stride ≤ 65537) (count : lines ≤ consumed)
    (narrow : stride < 8192 ∨ lines ≤ 32768)
    (machine : consumed = lines * stride % 2 ^ 32) :
    consumed = lines * stride := by
  have fits : lines * stride < 2 ^ 32 := by
    rcases narrow with small | few
    · have := Nat.mul_le_mul (show lines ≤ 2 ^ 19 - 1 by omega) (show stride ≤ 8191 by omega)
      omega
    · have := Nat.mul_le_mul few strideLimit
      omega
  rwa [Nat.mod_eq_of_lt fits] at machine

/-- The write ranges in PNG_PRESERVES. Even the final partial vector
    is allowed to touch the 16 bytes behind the last pixel. -/
def touched (bytes pitch first n pos : Nat) : Prop :=
  ∃ j, j < n ∧ (first + j) * pitch ≤ pos ∧ pos < (first + j) * pitch + bytes + 16

variable {bytes pitch first n pos k i : Nat}

/-- PNG_LAST_STORE records the last slot which can have changed this
    byte. The newest slot is the end of the appended batch. -/
theorem appended {newest slot : Nat} (endPos : newest + 1 = first + n)
    (ordered : slot ≤ newest) (fresh : newest - slot < n)
    (hit : slot * pitch ≤ pos ∧ pos < slot * pitch + bytes + 16) :
    touched bytes pitch first n pos := by
  refine ⟨slot - first, by omega, ?_⟩
  rwa [show first + (slot - first) = slot by omega]

/-- In a plain canvas a vector can extend into a later row. No earlier
    row is in any of the permitted write ranges. -/
theorem canvas_before (inside : k < bytes) (width : bytes ≤ pitch) (earlier : i < first) :
    ¬touched bytes pitch first n (i * pitch + k) := by
  rintro ⟨j, _, low, _⟩
  have next := Nat.mul_le_mul_right pitch (show i + 1 ≤ first + j by omega)
  rw [Nat.succ_mul] at next
  omega

/-- In the ring, the padding is part of the slot. A change to this
    component must belong to the new row or pair. -/
theorem only_appended (inside : k < bytes) (width : bytes + 16 ≤ pitch)
    (hit : touched bytes pitch first n (i * pitch + k)) :
    first ≤ i ∧ i < first + n := by
  obtain ⟨j, limit, low, high⟩ := hit
  have equal : i = first + j := by
    rcases Nat.lt_trichotomy i (first + j) with h | h | h
    · have := separate h width
      omega
    · exact h
    · have := separate h width
      omega
  omega

namespace Ring

variable {α : Type} {expected before after : Nat → α} {r : Ring α} {direct : Bool}

def Stored (r : Ring α) (memory : Nat → α) (pitch k : Nat) : Prop :=
  ∀ i, i < 8 → memory (i * pitch + k) = r.slot i

/-- Read the new slots from physical memory. Only their components
    come from the kernel. All other values of push follow from the
    frame condition, including when a direct pair reuses the row above. -/
theorem stored_push (holds : Holds expected r) (old : Stored r before pitch k)
    (room : r.roomFor direct n) (inside : k < bytes) (width : bytes + 16 ≤ pitch)
    (restored : ∀ j, j < n → after ((r.next direct + j) * pitch + k) = expected (r.y + j))
    (kept : ∀ p, p < 7 * pitch + bytes → ¬touched bytes pitch (r.next direct) n p →
      after p = before p) :
    Holds expected (r.push direct n expected) ∧ Stored (r.push direct n expected) after pitch k := by
  refine ⟨pushed holds room, ?_⟩
  intro i bound
  simp only [push]
  split
  · rename_i h
    have wrote := restored (i - r.next direct) (by omega)
    rwa [show r.next direct + (i - r.next direct) = i by omega] at wrote
  · rename_i h
    have low := Nat.mul_le_mul_right pitch (show i ≤ 7 by omega)
    rw [kept _ (by omega) (fun hit => h (only_appended inside width hit))]
    exact old i bound

/-- info: 'Kotsubu.Spec.Png.Places.Ring.stored_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_push

end Ring
end Kotsubu.Spec.Png.Places
