import Spec.JpegUnits
import Spec.JpegSequentialBlock

/-! # From a writer's row of JPEG blocks to the positions in the scan

The first plane fills one or two lines of blocks in each row of
MCUs. The two smaller planes follow it in memory, but the scan
takes their blocks after the brightness blocks of each MCU. -/

namespace Kotsubu.Spec.Jpeg.SequentialOrder
open WalkFollowed

def parts (s : HeaderNames.Scan) (per : Nat) :=
  [SequentialBlock.component s 0 per per, SequentialBlock.component s 1 1 1,
    SequentialBlock.component s 1 1 1]

def channel (per i : Nat) := if i < per * per then 0 else 1 + i - per * per

def location (per x y i : Nat) : Place :=
  if i < per * per then ⟨channel per i, x * per + i % per, y * per + i / per⟩
  else ⟨channel per i, x * 1 + 0, y * 1 + 0⟩

def offset (per w x i : Nat) : Nat :=
  if i < per * per then (i / per * w + x) * per + i % per else i * w + x

def address (per w : Nat) (q : Place) : Nat :=
  if q.part = 0 then (q.y % per * w) * per + q.x else (per * per + q.part - 1) * w + q.x

variable {per x y w h i : Nat}

theorem order (s : HeaderNames.Scan) (size : per = 1 ∨ per = 2) (x y : Nat) :
    unit (parts s per) x y = (List.range (per * per + 2)).map (location per x y) := by
  have one : places 1 1 = [(0, 0)] := by decide
  rcases size with rfl | rfl
  · have three : List.range (1 * 1 + 2) = [0, 1, 2] := by decide
    rw [three]
    simp [unit, parts, SequentialBlock.component, List.zipIdx_cons, one, location, channel]
  · have four : places 2 2 = [(0, 0), (1, 0), (0, 1), (1, 1)] := by decide
    have six : List.range (2 * 2 + 2) = [0, 1, 2, 3, 4, 5] := by decide
    rw [six]
    simp [unit, parts, SequentialBlock.component, List.zipIdx_cons, one, four, location, channel]

theorem grid (s : HeaderNames.Scan) (size : per = 1 ∨ per = 2) (col : x < w) (row : y < h) :
    (interleaved (parts s per) w h)[y * w + x]? =
      some ((List.range (per * per + 2)).map (location per x y)) := by
  rw [← order s size]
  exact place_right _ col row

theorem alone (col : x < w) (row : y < h) :
    (Jpeg.alone w h)[y * w + x]? = some [⟨0, x, y⟩] := place_alone col row

theorem located (size : per = 1 ∨ per = 2) (col : x < w) (inside : i < per * per + 2) (y : Nat) :
    let q := location per x y i
    q.part = channel per i ∧ q.part < 3 ∧
    address per w q = offset per w x i ∧ offset per w x i < (per * per + 2) * w := by
  rcases size with rfl | rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp [location, address, channel, offset, Nat.mod_one] <;> omega
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [location, address, channel, offset] <;> omega

theorem item (s : HeaderNames.Scan) (size : per = 1 ∨ per = 2)
    (col : x < w) (row : y < h) (inside : i < per * per + 2) :
    ∃ mcu q, (interleaved (parts s per) w h)[y * w + x]? = some mcu ∧ mcu[i]? = some q ∧
      q.part = channel per i ∧ q.part < 3 ∧ address per w q = offset per w x i ∧
      offset per w x i < (per * per + 2) * w := by
  refine ⟨_, location per x y i, grid s size col row, ?_, located size col inside y⟩
  rw [List.getElem?_map, List.getElem?_range inside]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.SequentialOrder.order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms order

/-- info: 'Kotsubu.Spec.Jpeg.SequentialOrder.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grid

/-- info: 'Kotsubu.Spec.Jpeg.SequentialOrder.alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alone

/-- info: 'Kotsubu.Spec.Jpeg.SequentialOrder.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms located

/-- info: 'Kotsubu.Spec.Jpeg.SequentialOrder.item' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms item

end Kotsubu.Spec.Jpeg.SequentialOrder
