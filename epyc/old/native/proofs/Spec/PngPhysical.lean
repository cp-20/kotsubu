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

/-- complete_rows reserves two places when the next filter allows
    a pair. decode_rows may still use just one if the filters differ. -/
theorem reserved {pairs : Nat} (choice : pairs = 0 ∨ pairs = 1 ∧ direct)
    (noCopies : r.again = 0) (available : r.waiting ≠ 0 → r.newest + pairs < 7)
    (actual : 1 ≤ n ∧ n ≤ 1 + pairs) : r.roomFor direct n := by
  refine ⟨noCopies, ?_, fun h => ?_⟩
  · rcases choice with none | ⟨one, color⟩
    · exact .inl (by omega)
    · by_cases single : n = 1
      · exact .inl single
      · exact .inr ⟨by omega, color⟩
  · have := available h
    omega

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

/- A noninterlaced picture kept on a canvas uses the same fields and
   the same next and push as the ring, with no drains and no copies.
   There is no bound of eight here. The pitch is the full row width. -/
structure Canvas (expected : Nat → α) (r : Ring α) (memory : Nat → α)
    (height pitch k stride left : Nat) : Prop where
  bound : r.y ≤ height
  position : r.onCanvas
  remaining : left = (height - r.y) * stride
  live : ∀ i, i < r.y → memory (i * pitch + k) = expected i

variable {height stride left : Nat}

theorem Canvas.initial (spare : Nat → α) :
    Canvas expected (start spare) before height pitch k stride (height * stride) := by
  exact ⟨Nat.zero_le _, canvas_start spare, by simp [start], by simp [start]⟩

/-- The address of a new row is y times the pitch. Its final vector
    can reach unused space but never an earlier row. -/
theorem canvas_push (ok : Canvas expected r before height pitch k stride left)
    (inside : k < pitch) (positive : 0 < stride) (someRows : 0 < n) (fits : n * stride ≤ left)
    (restored : ∀ j, j < n → after ((r.next direct + j) * pitch + k) = expected (r.y + j))
    (kept : ∀ p, p < height * pitch → ¬touched pitch pitch (r.next direct) n p →
      after p = before p) :
    Canvas expected (r.push direct n expected) after height pitch k stride (left - n * stride) := by
  rw [ok.remaining] at fits
  obtain ⟨limit, remaining, _⟩ := consumed ok.bound positive fits
  obtain ⟨first, position⟩ := canvas_step ok.position direct someRows expected
  refine ⟨limit, position, ?_, ?_⟩
  · rwa [ok.remaining]
  · intro i hi
    change i < r.y + n at hi
    by_cases earlier : i < r.y
    · have nextRow := Nat.mul_le_mul_right pitch (show i + 1 ≤ height by omega)
      rw [Nat.succ_mul] at nextRow
      rw [first] at kept
      rw [kept _ (by omega) (canvas_before inside (Nat.le_refl _) earlier)]
      exact ok.live i earlier
    · have wrote := restored (i - r.y) (by omega)
      rwa [first, show r.y + (i - r.y) = i by omega] at wrote

theorem Canvas.finished (ok : Canvas expected r before height pitch k stride left)
    (done : left < stride) : ∀ i, i < height → before (i * pitch + k) = expected i := by
  rw [ok.remaining] at done
  have zero : height - r.y < 1 :=
    Nat.lt_of_mul_lt_mul_right (by simpa using done : (height - r.y) * stride < 1 * stride)
  exact fun i hi => ok.live i (by omega)

/-- info: 'Kotsubu.Spec.Png.Places.Ring.canvas_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canvas_push

end Ring
end Kotsubu.Spec.Png.Places
