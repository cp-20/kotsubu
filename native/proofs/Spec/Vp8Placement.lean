import Spec.Vp8Placed
import Spec.Vp8PlacementFollowed

/-! # The two checks on the layout in memory

The first is VP8_GETS_PLACE with the row products filled in. The second
is also checked against roomForRows, the guard used to compare every
access with its counterpart in the chosen layout. Both functions here
come from vp8-placement.h. -/

namespace Kotsubu.Spec.Vp8.Placed

open PlacementFollowed

variable {pointer first row room half X : Nat} {left above : Bool}

/-- No machine-word additions in the offsets wrap for a reader layout. -/
theorem Reader.offsets (r : Reader pointer first row room half X left above)
    (any : Any) (s : State) (place color apart stride : Nat) :
    vp8SaysOffsets any s place color apart stride (row * (2 * half)) (room * (2 * half)) X (2 * half) = 1 ↔
    let l := layout pointer row room half X left above
    place = l.place ∧ color = l.color ∧ apart = l.apart ∧ stride = 2 * half := by
  have bounds := r.fits.bounds
  simp only [layout] at bounds
  have rowOrder : row * (2 * half) ≤ room * (2 * half) := Nat.mul_le_mul_right _ (Nat.le_of_lt r.rows)
  have small := r.size
  have hx := r.width
  have high := r.large
  simp only [vp8SaysOffsets, layout, Nat.reducePow, Bool.toNat_eq_one, Bool.and_eq_true, beq_iff_eq]
  omega

/-- A contiguous allocation satisfying Fits passes the compiled guard
    even when its last byte has address 0xffffffff. -/
theorem Fits.room_ok {l : Layout} (f : Fits l) (any : Any) (s : State) :
    vp8SaysRoom any s l.pointer l.place l.color l.apart l.half l.left.toNat l.above.toNat = 1 := by
  rcases l with ⟨pointer, half, place, color, apart, left, above⟩
  obtain ⟨lo, hi, small, back, y, u, v⟩ := f
  have high : half ≤ 16384 := hi
  have end7 : 7 * half < 4294967296 := by omega
  have last : pointer + color + apart + 7 * half + 8 ≤ 4294967296 := v
  have end64 : pointer + color + apart + 7 * half + 8 < 18446744073709551616 := by omega
  cases left <;> cases above <;>
    simp [vp8SaysRoom, margin, Nat.mod_eq_of_lt end7, Nat.mod_eq_of_lt end64] at * <;> omega

/-- Conversely, any 32-bit starting pointer accepted by the machine
    tests satisfies the mathematical bounds, including separation of
    each pair of planes. -/
theorem layout_of_room {l : Layout} (any : Any) (s : State) (ptr : l.pointer < 2 ^ 32)
    (accept : vp8SaysRoom any s l.pointer l.place l.color l.apart l.half l.left.toNat l.above.toNat = 1) : Fits l := by
  rcases l with ⟨pointer, half, place, color, apart, left, above⟩
  dsimp only at ptr accept
  simp only [vp8SaysRoom, Bool.toNat_eq_one, Bool.and_eq_true, decide_eq_true_eq, Nat.reducePow] at accept ptr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lo, hi⟩, y⟩, u⟩, v⟩, start⟩, other⟩, split⟩, last⟩ := accept
  refine ⟨lo, hi, ⟨y, u, v⟩, ?_, ?_, ?_, ?_⟩
  · clear other split last
    cases left <;> cases above <;> simp [margin] at start ⊢ <;> omega
  · clear start split last
    cases left <;> cases above <;> simp [margin] at other ⊢ <;> omega
  · clear start other last
    cases left <;> cases above <;> simp [margin] at split ⊢ <;> omega
  · clear start other split
    have end7 : 7 * half < 4294967296 := by omega
    simp only [Nat.mod_eq_of_lt end7, Nat.mod_add_mod] at last
    rw [Nat.mod_eq_of_lt (by omega)] at last
    exact last
/-- From the actual arguments of the reader to the guard and the precise
    layout used in Reader.position and file_sample. -/
theorem Reader.checked (r : Reader pointer first row room half X left above)
    (any : Any) (s : State) {place color apart stride : Nat}
    (given : vp8SaysOffsets any s place color apart stride (row * (2 * half)) (room * (2 * half)) X (2 * half) = 1) :
    stride = 2 * half ∧
    (Layout.mk pointer half place color apart left above) = layout pointer row room half X left above ∧
    vp8SaysRoom any s pointer place color apart half left.toNat above.toNat = 1 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (r.offsets any s _ _ _ _).mp given
  exact ⟨rfl, rfl, r.fits.room_ok any s⟩

/-- info: 'Kotsubu.Spec.Vp8.Placed.Reader.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reader.checked

end Kotsubu.Spec.Vp8.Placed
