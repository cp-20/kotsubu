import Spec.PngRow
import Spec.PngRowFollowed

/-! # The formulas of png-row.h are those of the definition

The kernels of png-reader.c promise what they make of a row, with the formulas of memory/png-row.h.
lean.mjs has translated the same ones to `PngRowFollowed.lean`. Here they are compared with
`FilterStatement` and `PaintStatement` in PngRow.lean, for each byte of a row and each color of a pixel. -/

namespace Kotsubu.Spec.Png.Places

open RowFollowed

variable {any : Any} {s : State}

/- ---- Filters ---- -/

/-- What png_row_restored() adds to a byte is what the filter has taken away. -/
theorem restored_same {filter raw left up corner : Nat} (known : filter ≤ 4) (hr : raw < 256) (hl : left < 256) (hu : up < 256) (hc : corner < 256) :
    pngRowRestored any s filter raw left up corner = (raw + taken filter left up corner).toUInt8.toNat := by
  have byte (n : Nat) : n.toUInt8.toNat = n % 256 := rfl
  have half : ((left : Int) + up).tdiv 2 = ((left + up) / 2 : Nat) := rfl
  rw [byte]
  unfold pngRowRestored
  match filter, known with
  | 0, _ | 1, _ | 2, _ => simp [taken] <;> omega
  | 3, _ => simp [taken, half]; omega
  | 4, _ =>
    simp only [taken, paeth]
    simp
    repeat' split
    all_goals omega

/-- So a byte of a row is right if this program says so, with the three bytes that it comes from. -/
theorem restored_byte {filter step k : Nat} {raw above row : File} (known : filter ≤ 4) :
    pngRowRestored any s filter (raw.get! k).toNat (if k < step then 0 else (row.get! (k - step)).toNat : Nat) (above.get! k).toNat
      (if k < step then 0 else (above.get! (k - step)).toNat : Nat) = (restoredByte filter step raw above row k).toNat := by
  have small (b : File) (j : Nat) : (b.get! j).toNat < 256 := UInt8.toNat_lt _
  have left (b : File) : (if k < step then 0 else (b.get! (k - step)).toNat : Nat) < 256 := by split; decide; exact small ..
  exact restored_same known (small ..) (left _) (small ..) (left _)

/- ---- Samples ---- -/

/-- The index of a pixel, from the byte that has it -/
theorem index_same {row : File} {depth x : Nat} (few : depth = 1 ∨ depth = 2 ∨ depth = 4 ∨ depth = 8) :
    pngRowIndex any s depth (row.get! (pngRowPlace any s depth x)).toNat x = sample row depth x := by
  have place : pngRowPlace any s depth x = x * depth / 8 := by
    rcases few with rfl | rfl | rfl | rfl <;> simp [pngRowPlace] <;> omega
  have byte := UInt8.toNat_lt (row.get! (x * depth / 8))
  rw [place]
  unfold sample
  generalize (row.get! (x * depth / 8)).toNat = b at *
  have bits (k n : Nat) : (b >>> k) &&& (2 ^ n - 1) = b / 2 ^ k % 2 ^ n := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  rcases few with rfl | rfl | rfl | rfl
  · have at' : (7 + (2 ^ 32 - x % 8)) % 2 ^ 32 = 8 - 1 - x * 1 % 8 := by omega
    simpa [pngRowIndex, at'] using bits (8 - 1 - x * 1 % 8) 1
  · have at' : (6 + (2 ^ 32 - x % 4 * 2 % 2 ^ 32)) % 2 ^ 32 = 8 - 2 - x * 2 % 8 := by omega
    simpa [pngRowIndex, at'] using bits (8 - 2 - x * 2 % 8) 2
  · have at' : (4 + (2 ^ 32 - x % 2 * 4 % 2 ^ 32)) % 2 ^ 32 = 8 - 4 - x * 4 % 8 := by omega
    simpa [pngRowIndex, at'] using bits (8 - 4 - x * 4 % 8) 4
  · have at' : x * 8 % 8 = 0 := by omega
    simp [pngRowIndex, at'] <;> omega

/-- With 8 or 16 bits, a sample begins at a byte of its own. -/
theorem sample_bytes (row : File) (k : Nat) : sample row 8 k = (row.get! k).toNat ∧ sample row 16 k = 256 * (row.get! (2 * k)).toNat + (row.get! (2 * k + 1)).toNat := by
  refine ⟨?_, rfl⟩
  have byte := UInt8.toNat_lt (row.get! k)
  simp [sample]

/- ---- Colors ---- -/

/-- Blue, green, red and alpha of a pixel, as they stand in memory -/
def channel (c : Color) : Nat → UInt8
  | 0 => c.b
  | 1 => c.g
  | 2 => c.r
  | _ => c.a

/-- The levels of samples without a gamma -/
theorem level_same {depth v : Nat} (few : if depth = 16 then v < 65536 else v < 256) :
    pngRowLevel any s depth v = (plainLevel depth v).toNat := by
  have byte (n : Nat) : n.toUInt8.toNat = n % 256 := rfl
  unfold pngRowLevel plainLevel
  by_cases deep : depth = 16
  · subst deep; simp at few ⊢; omega
  · simp [deep] at few ⊢; omega

/-- A pixel without a table. Each color comes from the sample that png_row_which() names. Alpha is a sample, too, or
    depends on the transparent color. -/
theorem painted {i : Info} {levels : Nat → UInt8} {samples : List Nat} {c n : Nat} (none : i.entries = 0) (one : c < 4)
    (kind : i.type = 0 ∧ n = 1 ∨ i.type = 2 ∧ n = 3 ∨ i.type = 4 ∧ n = 2 ∨ i.type = 6 ∧ n = 4) (count : samples.length = n) :
    channel (i.paint levels samples) c =
      if c = 3 then
        if i.type = 4 ∨ i.type = 6 then plainLevel i.depth samples[pngRowWhich any s i.type c]!
        else if i.key = some samples then 0 else 255
      else levels samples[pngRowWhich any s i.type c]! := by
  have four : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases kind with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp count
    rcases four with rfl | rfl | rfl | rfl <;> simp [Info.paint, none, t, channel, pngRowWhich]
  · match samples, count with
    | [a, b, d], _ => rcases four with rfl | rfl | rfl | rfl <;> simp [Info.paint, none, t, channel, pngRowWhich]
  · match samples, count with
    | [a, b], _ => rcases four with rfl | rfl | rfl | rfl <;> simp [Info.paint, none, t, channel, pngRowWhich]
  · match samples, count with
    | [a, b, d, e], _ => rcases four with rfl | rfl | rfl | rfl <;> simp [Info.paint, none, t, channel, pngRowWhich]

/-- A pixel with a table has the levels of its color. -/
theorem looked_up {i : Info} {levels : Nat → UInt8} {index c : Nat} (some : i.entries ≠ 0) (one : c < 4) :
    channel (i.paint levels [index]) c =
      if c = 3 then (i.table index).a else levels (channel (i.table index) c).toNat := by
  have four : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases four with rfl | rfl | rfl | rfl <;> simp [Info.paint, some, channel]

/- ---- Examples ---- -/

private def any' : Any := default
private def s' : State := default

-- Ties of the fourth filter: left comes first, and then the byte above.
#guard pngRowRestored any' s' 4 1 10 10 20 == 11 && pngRowRestored any' s' 4 1 10 30 20 == 21 && pngRowRestored any' s' 4 0 7 9 8 == 8
-- 0x1b has the indices 0, 1, 2 and 3.
#guard (List.range 4).map (pngRowIndex any' s' 2 0x1b) == [0, 1, 2, 3]
#guard (List.range 4).map (pngRowWhich any' s' 6) == [2, 1, 0, 3] && (List.range 4).map (pngRowWhich any' s' 4) == [0, 0, 0, 1]
#guard pngRowLevel any' s' 16 128 == 0 && pngRowLevel any' s' 16 129 == 1 && pngRowLevel any' s' 8 129 == 129

/-- info: 'Kotsubu.Spec.Png.Places.restored_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms restored_byte
/-- info: 'Kotsubu.Spec.Png.Places.painted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms painted

end Kotsubu.Spec.Png.Places
