import Spec.WriterSaid

/-! # Keep every palette index when packing the rows

The input to each join has one, two, or four significant bits in
each byte. Odd rows get a zero for the missing neighbour. Following
a single pixel through the successive halvings accounts for the
rounding of the row length at every join. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (divRoundUp widthBits)

namespace Packing

def Few (bits : Nat) := bits = 1 ∨ bits = 2 ∨ bits = 4

def Fits (bits w h : Nat) (p : Nat → Nat) :=
  ∀ y < h, ∀ x < w, p (y * w + x) < 2 ^ bits

def half (w : Nat) := (w + 1) / 2

/-- The visible bytes of join_indices. -/
def Join (bits w h : Nat) (a b : Nat → Nat) :=
  ∀ y < h, ∀ j < half w, b (y * half w + j) =
    a (y * w + 2 * j) + 2 ^ bits * (if 2 * j + 1 < w then a (y * w + (2 * j + 1)) else 0)

/-- Each step in pack_indices switches the input and output planes.
    At the end only the visible part of each row has to be copied. -/
inductive Packed (h : Nat) : Nat → Nat → (Nat → Nat) → Nat → (Nat → Nat) → Prop
  | full {w : Nat} {a b : Nat → Nat}
      (copy : ∀ y < h, ∀ x < w, b (y * w + x) = a (y * w + x)) : Packed h 8 w a w b
  | next {bits w row : Nat} {a b c : Nat → Nat}
      (few : Few bits) (joined : Join bits w h a b)
      (rest : Packed h (2 * bits) (half w) b row c) : Packed h bits w a row c

variable {bits w h x y row : Nat} {a b c : Nat → Nat}

private theorem left {j : Nat} (hj : j < half w) : 2 * j < w := by
  unfold half at hj
  omega

theorem Join.fits (j : Join bits w h a b) (few : Few bits) (fit : Fits bits w h a) :
    Fits (2 * bits) (half w) h b := by
  intro r hr i hi
  rw [j r hr i hi]
  have low := fit r hr _ (left hi)
  have high : (if 2 * i + 1 < w then a (r * w + (2 * i + 1)) else 0) < 2 ^ bits := by
    split
    next extra => exact fit _ hr _ extra
    · exact Nat.two_pow_pos _
  rcases few with rfl | rfl | rfl <;> omega

/-- Read one of the two indices in the output. -/
theorem Join.read (j : Join bits w h a b) (few : Few bits) (fit : Fits bits w h a)
    (hy : y < h) (hx : x < w) :
    b (y * half w + x / 2) / 2 ^ (bits * (x % 2)) % 2 ^ bits = a (y * w + x) := by
  rw [j y hy (x / 2) (by unfold half; omega)]
  have low := fit y hy _ (left (by unfold half; omega : x / 2 < half w))
  by_cases even : x % 2 = 0
  · rw [even, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low, show 2 * (x / 2) = x by omega]
  · have odd : x % 2 = 1 := by omega
    have right : 2 * (x / 2) + 1 = x := by omega
    rw [odd, right, ite_eq_left hx, Nat.mul_one]
    have high := fit y hy x hx
    rcases few with rfl | rfl | rfl <;> omega

def atByte (v bits x : Nat) := v / 2 ^ (bits * (x % (8 / bits))) % 2 ^ bits

private theorem split_byte (v x : Nat) (few : Few bits) :
    atByte v bits x =
      atByte v (2 * bits) (x / 2) / 2 ^ (bits * (x % 2)) % 2 ^ bits := by
  have mod : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨
      x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  have half_x : x / 2 % 4 = x % 8 / 2 := by omega
  have quarter : x / 2 % 2 = x % 8 / 2 % 2 := by omega
  have four : x % 4 = x % 8 % 4 := by omega
  have two : x % 2 = x % 8 % 2 := by omega
  unfold atByte
  rcases few with rfl | rfl | rfl <;>
    rcases mod with k | k | k | k | k | k | k | k <;>
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.mod_one, half_x, quarter, four, two, k,
      Nat.reduceMod, Nat.reducePow] <;> omega

theorem Packed.width (p : Packed h bits w a row b) :
    row = divRoundUp w (8 / bits) := by
  induction p with
  | full => simp [divRoundUp]
  | next few _ _ ih =>
    rw [ih]
    unfold half divRoundUp
    rcases few with rfl | rfl | rfl <;> omega

theorem Packed.fits (p : Packed h bits w a row b) (fit : Fits bits w h a) :
    Fits 8 row h b := by
  induction p with
  | full copy =>
    intro y hy x hx
    rw [copy y hy x hx]
    exact fit y hy x hx
  | next few joined _ ih => exact ih (joined.fits few fit)

theorem Packed.read (p : Packed h bits w a row b) (fit : Fits bits w h a)
    (hy : y < h) (hx : x < w) :
    atByte (b (y * row + x / (8 / bits))) bits x = a (y * w + x) := by
  induction p generalizing x with
  | full copy =>
    unfold atByte
    rw [show 8 / 8 = 1 by decide, Nat.mod_one, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
        Nat.div_one, copy y hy x hx, Nat.mod_eq_of_lt (fit y hy x hx)]
  | @next bits w row a b c few joined rest ih =>
    have place : x / (8 / bits) = x / 2 / (8 / (2 * bits)) := by
      rcases few with rfl | rfl | rfl <;> omega
    rw [split_byte _ _ few, place,
        ih (joined.fits few fit) (by unfold half; omega : x / 2 < half w)]
    exact joined.read few fit hy hx

end Packing

/-- What index_pixels and sort_colors say about each input pixel.
    Pixels here are the intended colors after the writer's threshold
    for clearing very transparent pixels. -/
structure Indexed (n w h stride : Nat) (pixels colors ranks value : Nat → Nat) where
  used : Nat
  enough : used ≤ n
  row : Nat
  original : Nat → Nat
  plane : Nat → Nat
  index : ∀ y < h, ∀ x < w, plane (y * w + x) < used ∧
    original (plane (y * w + x)) = pixels (y * stride + x)
  all : ∀ i < 256, ranks i < used
  rank : ∀ i < used, ranks i < used ∧ colors (ranks i) = original i
  packed : Packing.Packed h (8 / 2 ^ widthBits n) w plane row value

variable {n w h stride : Nat} {pixels colors ranks value : Nat → Nat}

/-- Each occupied slot has a source pixel. With an initially empty
    palette the index_pixels observer covers all slots, even the one
    installed before the row loop. The offset is in the input stride. -/
def Indexed.origins (p : Indexed n w h stride pixels colors ranks value) : Prop :=
  ∀ i < p.used, ∃ y < h, ∃ x < w, ∃ offset, offset = y * stride ∧
    p.original i = pixels (offset + x)

/-- Check the entries before sorting, before any repetition of the
    last entry to pad the palette in the file. -/
theorem Indexed.alphas (p : Indexed n w h stride pixels colors ranks value) (seen : p.origins) :
    (∀ i < p.used, p.original i >>> 24 = 255) ↔
    ∀ y < h, ∀ x < w, pixels (y * stride + x) >>> 24 = 255 := by
  constructor
  · intro slots y hy x hx
    obtain ⟨lt, same⟩ := p.index y hy x hx
    rw [← same]
    exact slots _ lt
  · intro picture i hi
    obtain ⟨y, hy, x, hx, offset, place, same⟩ := seen i hi
    rw [same, place]
    exact picture y hy x hx

/-- sort_colors returns the bitwise intersection of the alpha bytes.
    The caller compares that value with 255 when it writes the header. -/
theorem Indexed.flag (p : Indexed n w h stride pixels colors ranks value) (seen : p.origins)
    {mark : Int} {alpha : Nat} (bit : mark = if alpha = 255 then 1 else 0)
    (forward : (∀ i < p.used, p.original i >>> 24 = 255) → alpha = 255)
    (back : alpha = 255 → ∀ i < p.used, p.original i >>> 24 = 255) :
    mark ≠ 0 ↔ ∀ y < h, ∀ x < w, pixels (y * stride + x) >>> 24 = 255 := by
  rw [← p.alphas seen, ← (show (alpha = 255) ↔ _ from ⟨back, forward⟩), bit]
  split <;> omega

private theorem capacity (few : n ≤ 256) :
    n ≤ 2 ^ (8 / 2 ^ widthBits n) ∧ 2 ^ (8 / 2 ^ widthBits n) ≤ 256 := by
  unfold widthBits
  split
  · omega
  split
  · omega
  split <;> omega

theorem Indexed.small (p : Indexed n w h stride pixels colors ranks value) (few : n ≤ 256) :
    ∀ i < 2 ^ (8 / 2 ^ widthBits n), ranks i < 2 ^ (8 / 2 ^ widthBits n) := by
  intro i hi
  obtain ⟨fits, byte⟩ := capacity few
  have := p.all i (by omega)
  have := p.enough
  omega

/-- Every byte in the packed rectangle fits, including the partial
    byte at the right edge. No bytes beyond the rectangle are read. -/
theorem Indexed.bytes (p : Indexed n w h stride pixels colors ranks value) (few : n ≤ 256) :
    ∀ i < divRoundUp w (2 ^ widthBits n) * h, value i < 256 := by
  have fit : Packing.Fits (8 / 2 ^ widthBits n) w h p.plane := by
    intro y hy x hx
    exact Nat.lt_of_lt_of_le (p.index y hy x hx).1 (Nat.le_trans p.enough (capacity few).1)
  have shape : 8 / (8 / 2 ^ widthBits n) = 2 ^ widthBits n := by
    unfold widthBits
    split
    · decide
    split
    · decide
    split <;> decide
  have row := p.packed.width
  rw [shape] at row
  rw [← row]
  intro i inside
  rw [Nat.mul_comm] at inside
  have pos : 0 < p.row := Nat.pos_of_ne_zero (by intro e; rw [e, Nat.mul_zero] at inside; omega)
  have sample := p.packed.fits fit (i / p.row) ((Nat.div_lt_iff_lt_mul pos).mpr inside)
    (i % p.row) (Nat.mod_lt _ pos)
  rw [Nat.mul_comm (i / p.row), Nat.div_add_mod] at sample
  exact sample

theorem Indexed.read (p : Indexed n w h stride pixels colors ranks value) (few : n ≤ 256) :
    ∀ y < h, ∀ x < w, indexAt n w value x y = p.plane (y * w + x) := by
  have shape : 8 / (8 / 2 ^ widthBits n) = 2 ^ widthBits n := by
    unfold widthBits
    split
    · decide
    split
    · decide
    split <;> decide
  have fit : Packing.Fits (8 / 2 ^ widthBits n) w h p.plane := by
    intro y hy x hx
    exact Nat.lt_of_lt_of_le (p.index y hy x hx).1 (Nat.le_trans p.enough (capacity few).1)
  intro y hy x hx
  have read := p.packed.read fit hy hx
  unfold Packing.atByte at read
  rw [p.packed.width, shape] at read
  exact read

theorem Indexed.pixel (p : Indexed n w h stride pixels colors ranks value) (few : n ≤ 256) :
    ∀ y < h, ∀ x < w, ranks (indexAt n w value x y) < n ∧
      colors (ranks (indexAt n w value x y)) = pixels (y * stride + x) := by
  intro y hy x hx
  rw [p.read few y hy x hx]
  have original := p.index y hy x hx
  have sorted := p.rank _ original.1
  exact ⟨Nat.lt_of_lt_of_le sorted.1 p.enough, sorted.2.trans original.2⟩

end Kotsubu.Spec.Writer.Followed
