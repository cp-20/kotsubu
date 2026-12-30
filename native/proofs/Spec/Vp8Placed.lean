import Spec.Vp8DrawnAround

/-! # The rows used by put_smoothed

The compiled proof lossy_placed names a byte by its plane, row and
column. The rows need not be adjacent. Here are the layout conditions
of that proof, why the reader meets them, and why those names identify
different bytes even in the four rows or columns next to a macroblock.
Coordinates in this file have four added to them, so the neighbours of
the first sample (4, 4) also have natural coordinates. -/

namespace Kotsubu.Spec.Vp8.Placed

/-- The coordinates relative to a macroblock that the filter may read.
    The corner where both coordinates are small is not part of an edge. -/
structure Cell (left above : Bool) (n x y : Nat) : Prop where
  column : x < n + 4
  row : y < n + 4
  fromLeft : x < 4 → left ∧ 4 ≤ y
  fromAbove : y < 4 → above ∧ 4 ≤ x

def margin (left above : Bool) (step : Nat) : Nat :=
  if above then 4 * step else if left then 4 else 0

/-- Offsets relative to the beginning of the three planes. -/
structure Layout where
  pointer : Nat
  half : Nat
  place : Nat
  color : Nat
  apart : Nat
  left : Bool
  above : Bool

def side (p : Nat) : Nat := if p = 0 then 16 else 8

def Layout.step (l : Layout) (p : Nat) : Nat :=
  if p = 0 then 2 * l.half else l.half

def Layout.start (l : Layout) (p : Nat) : Nat :=
  if p = 0 then l.place else if p = 1 then l.color else l.color + l.apart

/-- The guard fits in placedRows. The upper bounds also keep the additions
    in its 32-bit comparisons from wrapping. -/
structure Fits (l : Layout) : Prop where
  small : 16 ≤ l.half
  large : l.half ≤ 16384
  bounds : l.place ≤ 2 ^ 30 ∧ l.color ≤ 2 ^ 30 ∧ l.apart ≤ 2 ^ 30
  before : margin l.left l.above (2 * l.half) ≤ l.place
  first : l.place + 15 * (2 * l.half) + 16 + margin l.left l.above l.half ≤ l.color
  second : 7 * l.half + 8 + margin l.left l.above l.half ≤ l.apart
  last : l.pointer + l.color + l.apart + 7 * l.half + 8 ≤ 2 ^ 32

/-- The parts of VP8_READER, VP8_ROW_FITS and VP8_GETS_SEAMS
    needed here. row counts only the rows still in memory. -/
structure Reader (pointer first row room half X : Nat) (left above : Bool) : Prop where
  rows : row < room
  width : 16 * (X + 1) ≤ 2 * half
  small : 16 ≤ half
  large : half ≤ 16384
  size : room * (2 * half) ≤ 2 ^ 25
  allocated : pointer + 24 * (room * (2 * half)) ≤ 2 ^ 32
  kept : first = 0 ∨ 1 ≤ row
  onLeft : left → 0 < X
  onTop : above → 0 < first + row

/-- VP8_GETS_PLACE in vp8-samples.h. -/
def layout (pointer row room half X : Nat) (left above : Bool) : Layout :=
  let stride := 2 * half
  let plane := room * stride
  let beginRow := row * stride
  ⟨pointer, half, 16 * beginRow + 16 * X, 16 * plane + 4 * beginRow + 8 * X, 4 * plane, left, above⟩

variable {pointer first row room half X : Nat} {left above : Bool}

theorem Reader.fits (r : Reader pointer first row room half X left above) :
    Fits (layout pointer row room half X left above) := by
  obtain ⟨rows, width, small, large, size, allocated, kept, onLeft, onTop⟩ := r
  have endRow := Nat.mul_le_mul_right (2 * half) rows
  rw [Nat.succ_mul] at endRow
  have pre : above → 2 * half ≤ row * (2 * half) := by
    intro top
    have := onTop top
    simpa using Nat.mul_le_mul_right (2 * half) (show 1 ≤ row by omega)
  cases left <;> cases above <;> constructor <;> simp [layout, margin] at * <;> omega

/-- Adding four rows and columns avoids subtraction at the left and top. -/
def Points (l : Layout) (p x y byte : Nat) : Prop :=
  byte + 4 * l.step p + 4 = l.start p + y * l.step p + x

theorem Cell.interval {n step start x y byte : Nat} (c : Cell left above n x y)
    (size : 1 ≤ step) (here : byte + 4 * step + 4 = start + y * step + x) :
    start ≤ byte + margin left above step ∧ byte < start + (n - 1) * step + n := by
  obtain ⟨col, line, fromLeft, fromAbove⟩ := c
  have stop := Nat.mul_le_mul_right step (show y ≤ (n - 1) + 4 by omega)
  rw [Nat.add_mul] at stop
  have back : 4 ≤ y → 4 * step ≤ y * step := fun h => Nat.mul_le_mul_right step h
  unfold margin
  by_cases top : y < 4
  · obtain ⟨a, b⟩ := fromAbove top
    simp only [a, ite_true]
    omega
  have := back (by omega)
  by_cases side : x < 4
  · obtain ⟨a, b⟩ := fromLeft side
    simp only [a, ite_true]
    split <;> omega
  split <;> first | omega | (split <;> omega)

variable {l : Layout} {p x y byte : Nat}

/-- A read or write in the named rectangle stays in its plane. -/
theorem Fits.plane (f : Fits l) (hp : p < 3) (c : Cell l.left l.above (side p) x y)
    (atByte : Points l p x y byte) :
    l.pointer + byte < 2 ^ 32 ∧
    (p = 0 ∧ byte < l.color - margin l.left l.above l.half ∨
     p = 1 ∧ l.color - margin l.left l.above l.half ≤ byte ∧ byte < l.color + l.apart - margin l.left l.above l.half ∨
     p = 2 ∧ l.color + l.apart - margin l.left l.above l.half ≤ byte) := by
  obtain ⟨small, large, bounds, before, one, two, last⟩ := f
  have step : 1 ≤ l.step p := by unfold Layout.step; split <;> omega
  have range := c.interval step atByte
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;>
    simp only [side, Layout.step, Layout.start, ite_true, show ¬ (1 = 0) by decide,
      show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ite_false] at range <;> omega

/-- Substitution by byte names in the compiled proof never merges two
    distinct inputs, even if they belong to the same row. -/
theorem Fits.unique (f : Fits l) {q u v : Nat} (hp : p < 3) (hq : q < 3)
    (a : Cell l.left l.above (side p) x y) (b : Cell l.left l.above (side q) u v)
    (one : Points l p x y byte) (two : Points l q u v byte) :
    p = q ∧ x = u ∧ y = v := by
  have ap := (f.plane hp a one).2
  have bp := (f.plane hq b two).2
  obtain rfl : p = q := by omega
  have room : side p + 4 ≤ l.step p := by
    have := f.small
    unfold side Layout.step
    split <;> omega
  have col := a.column
  have col' := b.column
  unfold Points at one two
  have same : v * l.step p + u = y * l.step p + x := by omega
  exact ⟨rfl, (Smoothed.index_same (x := u) (c := x) (w := l.step p) (by omega) (by omega)).mp same.symm⟩

def columnOf (p X x : Nat) := side p * X + x - 4
def rowOf (p first row y : Nat) := side p * (first + row) + y - 4

theorem Reader.position (r : Reader pointer first row room half X left above)
    (hp : p < 3) (c : Cell left above (side p) x y) :
    Points (layout pointer row room half X left above) p x y
      (Drawn.address p first room (2 * half) (columnOf p X x) (rowOf p first row y)) := by
  have l : x < 4 → 0 < X := fun h => r.onLeft (c.fromLeft h).1
  have t : y < 4 → 0 < row := by
    intro h
    have := r.onTop (c.fromAbove h).1
    have := r.kept
    omega
  have width : side p = 16 ∨ side p = 8 := by unfold side; split <;> simp
  have a : 4 + columnOf p X x = side p * X + x := by
    unfold columnOf
    rcases width with h | h <;> rw [h] <;> omega
  have b : 4 + (rowOf p first row y - side p * first) = side p * (first + row) + y - side p * first := by
    unfold rowOf
    rcases width with h | h <;> rw [h] <;> omega
  have same : Drawn.address p first room (2 * half) (columnOf p X x) (rowOf p first row y) +
        4 * (layout pointer row room half X left above).step p + 4 =
      Drawn.address p first room (2 * half) (side p * X + x) (side p * (first + row) + y) := by
    have half' : 2 * half / 2 = half := by omega
    unfold Drawn.address Layout.step
    simp only [layout, half']
    split
    · next h =>
      simp only [side, h, ite_true] at a b ⊢
      rw [← b, Nat.mul_add, Nat.mul_comm (2 * half) 4]
      omega
    · next h =>
      simp only [side, h, ite_false] at a b ⊢
      rw [← b, Nat.mul_add, Nat.mul_comm half 4]
      omega
  unfold Points
  rw [same]
  have addr := Drawn.place_right first room half X row x y
  have half' : 2 * half / 2 = half := by omega
  simp only [half'] at addr
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
  · exact addr.1
  · exact addr.2.1
  · exact addr.2.2

/-- A layout describes an arbitrary choice of sample values, including
    neighbours. Cells can be named independently, as in lossy_placed. -/
theorem Fits.independent (f : Fits l) (samples : Nat → Nat → Nat → Nat) :
    ∃ bytes : Nat → Nat, ∀ p x y b, p < 3 → Cell l.left l.above (side p) x y →
      Points l p x y b → bytes (l.pointer + b) = samples p x y := by
  let Names := fun i p x y => p < 3 ∧ Cell l.left l.above (side p) x y ∧
    ∃ b, Points l p x y b ∧ i = l.pointer + b
  have named (i : Nat) : ∃ value, ∀ p x y, Names i p x y → value = samples p x y := by
    by_cases any : ∃ p x y, Names i p x y
    · obtain ⟨p, x, y, hp, c, b, eq, start⟩ := any
      refine ⟨samples p x y, ?_⟩
      rintro q u v ⟨hq, d, b', eq', finish⟩
      obtain rfl : b = b' := by omega
      obtain ⟨rfl, rfl, rfl⟩ := f.unique hp hq c d eq eq'
      rfl
    exact ⟨0, fun p x y h => absurd ⟨p, x, y, h⟩ any⟩
  exact ⟨fun i => Classical.choose (named i), fun p x y b h c atByte =>
    Classical.choose_spec (named _) p x y ⟨h, c, b, atByte, rfl⟩⟩

def plane (p : Nat) : Drawn.Plane :=
  if p = 0 then Drawn.light else if p = 1 then Drawn.blue else Drawn.red

/-- Interpret the returned samples by the physical location of a named byte.
    Shown is the usual agreement with drawing, edge filtering and the order
    of the macroblocks. The row can be anywhere in the reader's window.
    Only rows that no later smoothing can change are handed on. -/
theorem file_sample {f : File} {t : Tag} {frame : Frame} {video : Video}
    (ht : readTag f = .ok t) (hf : readFrame f t = .ok frame) (hv : readVp8 f = .ok video)
    (r : Reader pointer first row room half X left above)
    (hp : p < 3) (c : Cell left above (side p) x y)
    {run : Drawn.Reading} (shown : Drawn.Shown (plane p) frame run)
    {rows : Nat} (positive : 0 < rows) (count : rows ≤ frame.h)
    (w : columnOf p X x < ((plane p).shown video).w)
    (h : rowOf p first row y < ((plane p).shown video).h)
    (stays : run.first (rows * frame.w) ≤ rowOf p first row y)
    (ready : rowOf p first row y < Drawn.finished (side p) frame.h rows)
    (bytes : Nat → Nat)
    (stored : ∀ u v b, Cell left above (side p) u v →
      Points (layout pointer row room half X left above) p u v b →
      bytes (pointer + b) = run.memory (rows * frame.w) (columnOf p X u) (rowOf p first row v)) :
    let i := Drawn.address p first room (2 * half) (columnOf p X x) (rowOf p first row y)
    pointer + i < 2 ^ 32 ∧
      UInt8.ofNat (bytes (pointer + i)) = ((plane p).shown video).at (columnOf p X x) (rowOf p first row y) := by
  have atByte := r.position hp c
  have known : plane p = Drawn.light ∨ plane p = Drawn.blue ∨ plane p = Drawn.red := by
    unfold plane
    split
    · exact .inl rfl
    · split <;> simp
  have n : (plane p).n = side p := by
    unfold plane side
    split <;> first | rfl | (split <;> rfl)
  refine ⟨(r.fits.plane hp c atByte).1, ?_⟩
  rw [stored x y _ c atByte]
  rw [← n] at ready
  exact (Drawn.rows_right f t frame video ht hf hv (plane p) known run shown rows positive count _ _ w h stays ready).symm

end Kotsubu.Spec.Vp8.Placed
