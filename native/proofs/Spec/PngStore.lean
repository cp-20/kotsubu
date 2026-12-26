import Spec.PngRing

/-! # Physical places and the order in which the resizer sees them -/

namespace Kotsubu.Spec.Png.Places

def pairs (n : Nat) : List Place :=
  (List.range n).flatMap fun j => [.canvas j, .ring j]

private theorem even {s : Layout} (adam : s.interlaced) (resize : s.resizing) (n : Nat) :
    (List.range (2 * n)).map (source s) = pairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append, ih]
    simp [pairs, List.range_succ, source, adam, resize, show (2 * n + 1) / 2 = n by omega]

/-- This is the order of resize_last_pass, followed by the last call in
    take_rows. At height one there are no pairs and no last-pass rows. -/
theorem delivery {s : Layout} (adam : s.interlaced) (resize : s.resizing) :
    (List.range s.h).map (source s) = pairs (s.h / 2) ++
      (if s.h % 2 = 1 then [.canvas (s.h / 2)] else []) := by
  split
  · rw [show List.range s.h = List.range (2 * (s.h / 2) + 1) by congr 1; omega,
      List.range_succ, List.map_append, even adam resize]
    simp [source, adam, resize]
  · rw [List.append_nil, ← even adam resize, show 2 * (s.h / 2) = s.h by omega]

/-- Both the full canvas and the one which saves only even rows have
    room for every row they are asked to store. -/
theorem canvas_index {s : Layout} {y : Nat} (inside : y < s.h) :
    (if s.resizing then y / 2 else y) < (if s.resizing then (s.h + 1) / 2 else s.h) := by
  split <;> omega

/-- In the other direction from sends_iff, every position visited by
    the reader actually lies in the image. -/
theorem pass_bounds {b : Bool} {p : Pass} (inPlan : p ∈ passes b) (w h : Nat) :
    across w p ≤ w ∧ down h p ≤ h ∧
    (∀ i, i < across w p → p.column + i * p.right < w) ∧
    (∀ j, j < down h p → p.row + j * p.down < h) := by
  cases b <;> simp [passes] at inPlan
  · subst p; simp [across, down]
  · rcases inPlan with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [across, down] <;>
      exact ⟨by omega, by omega, fun i hi => by omega, fun j hj => by omega⟩

/-- describe_rows uses all the bits at once. At a change of pass
    begin_rows uses the step, except for packed grayscale and indices. -/
theorem row_width (w samples depth : Nat)
    (allowed : (depth < 8 ∧ samples = 1) ∨ depth = 8 ∨ depth = 16) :
    1 + (w * (samples * depth) + 7) / 8 = 1 +
      (if depth < 8 then (w * depth + 7) / 8 else w * ((samples * depth + 7) / 8)) := by
  rcases allowed with ⟨small, rfl⟩ | rfl | rfl
  · simp [small]
  · simp [← Nat.mul_assoc, show (samples * 8 + 7) / 8 = samples by omega]
    omega
  · simp [← Nat.mul_assoc, show (samples * 16 + 7) / 8 = samples * 2 by omega]
    omega

/-- The reader may process either one row or a direct pair. A valid pass
    never has a partial row left in its byte count. -/
theorem consumed {height y n size : Nat} (inside : y ≤ height) (positive : 0 < size)
    (fits : n * size ≤ (height - y) * size) :
    y + n ≤ height ∧ (height - y) * size - n * size = (height - (y + n)) * size ∧
    ((height - y) * size < size ↔ y = height) := by
  have enough := Nat.le_of_mul_le_mul_right fits positive
  refine ⟨by omega, by rw [← Nat.sub_mul, Nat.sub_sub], ?_⟩
  constructor
  · intro last
    have : height - y < 1 := Nat.lt_of_mul_lt_mul_right (by simpa using last)
    omega
  · intro done; simp [done, positive]

/-- A ring slot has room for the extra bytes of a vector store. The same
    calculation separates the two sample lines. -/
theorem separate {i j bytes pitch : Nat} (order : i < j) (slack : bytes + 16 ≤ pitch) :
    i * pitch + bytes + 16 ≤ j * pitch := by
  have next := Nat.mul_le_mul_right pitch order
  rw [Nat.succ_mul] at next
  omega

/-- In a ring there are eight rows and the pitch includes 16 bytes of
    slack. In a canvas the rows follow each other with no space between
    them. The protective clamp of pixel_row and canvas_row never moves
    an in-bounds row, even with 32-bit arithmetic. -/
theorem unclamped {i rows pitch : Nat} (inside : i < rows)
    (height : rows ≤ 8192) (width : pitch ≤ 4 * 8192 + 16) :
    min (i * pitch) ((rows - 1) * pitch) = i * pitch ∧ rows * pitch + 16 < 2 ^ 32 := by
  have bound := Nat.mul_le_mul height width
  exact ⟨Nat.min_eq_left (Nat.mul_le_mul_right pitch (by omega)), by omega⟩

theorem pass_bytes {w h bits : Nat} (width : w ≤ 8192) (height : h ≤ 8192) (depth : bits ≤ 64) :
    let size := 1 + (w * bits + 7) / 8
    h * (size - 1) + h = h * size ∧ h * size ≤ 2 ^ 30 := by
  have small := Nat.mul_le_mul width depth
  have bound := Nat.mul_le_mul height (show 1 + (w * bits + 7) / 8 ≤ 65537 by omega)
  dsimp
  constructor
  · rw [← Nat.mul_succ]; congr 1; omega
  · omega

/-- info: 'Kotsubu.Spec.Png.Places.delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delivery

end Kotsubu.Spec.Png.Places
