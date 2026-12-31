import Spec.JpegLastFollowed
import Spec.WriterBits

/-! # Raw tokens of a refinement scan

Each known nonzero coefficient needs one bit. After a symbol the
writer takes consecutive groups of at most sixteen such bits from
the packed string. Recover that part of the string in file order. -/

namespace Kotsubu.Spec.Jpeg.Last
open LastFollowed

/-- Concatenate the payloads of the first `count` tokens. -/
def bits (token : Nat → Nat) (n : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => bits token n k ++ Writer.high (min 16 (n - 16 * k)) (token k)

theorem length (token : Nat → Nat) (n k : Nat) :
    (bits token n k).length = min n (16 * k) := by
  induction k with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits, List.length_append, ih, Writer.high_length]
    omega

/-- No later word changes any bit of this word. -/
theorem at_entry (token : Nat → Nat) {n k i : Nat} (left : i < n) (written : i < 16 * k) :
    (bits token n k)[i]? =
      some ((token (i / 16)).testBit (min 16 (n - 16 * (i / 16)) - 1 - i % 16)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bits]
    by_cases before : i < 16 * k
    · rw [List.getElem?_append_left (by rw [length]; omega)]
      exact ih before
    · rw [List.getElem?_append_right (by rw [length]; omega), length,
        show min n (16 * k) = 16 * k by omega, show i / 16 = k by omega,
        show i % 16 = i - 16 * k by omega]
      have inside : i - 16 * k < min 16 (n - 16 * k) := by omega
      simp [Writer.high, Writer.Word.bits, List.getElem?_range inside]

/-- Read the arithmetic shared with the C contract. -/
def checked (token : Nat → Nat) (start stop i : Nat) : Bool :=
  let number := (jpegLastNumber {} {} i start).toNat
  let first := start + 16 * number
  let size := (jpegLastLength {} {} first stop).toNat
  let shift := (jpegLastShift {} {} size (i - first : Nat)).toNat
  (token number).testBit shift

theorem index (token : Nat → Nat) {start stop i : Nat} (low : start ≤ i) (high : i < stop) :
    checked token start stop i =
      (token ((i - start) / 16)).testBit
        (min 16 (stop - start - 16 * ((i - start) / 16)) - 1 - (i - start) % 16) := by
  have num : (jpegLastNumber {} {} i start).toNat = (i - start) / 16 := by
    unfold jpegLastNumber
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  have size : (jpegLastLength {} {} (start + 16 * ((i - start) / 16) : Nat) stop).toNat =
      min 16 (stop - start - 16 * ((i - start) / 16)) := by
    unfold jpegLastLength
    simp only [decide_eq_true_eq]
    split <;> omega
  dsimp only [checked]
  rw [num, size]
  unfold jpegLastShift
  congr 1
  omega

/-- The last word may be short and the source may start halfway
    through a word. The equality includes the empty segment. -/
theorem sequence (token source : Nat → Nat) (start stop : Nat)
    (matchBit : ∀ i, start ≤ i → i < stop →
      checked token start stop i = (source (i / 16)).testBit (15 - i % 16)) :
    bits token (stop - start) ((stop - start + 15) / 16) =
      (List.range (stop - start)).map fun j =>
        (source ((start + j) / 16)).testBit (15 - (start + j) % 16) := by
  apply List.ext_getElem?
  intro j
  by_cases inside : j < stop - start
  · have h := matchBit (start + j) (by omega) (by omega)
    rw [index token (by omega) (by omega), Nat.add_sub_cancel_left] at h
    rw [at_entry token inside (by omega), List.getElem?_map, List.getElem?_range inside, h]
    rfl
  · rw [List.getElem?_eq_none (by rw [length]; omega),
        List.getElem?_eq_none (by rw [List.length_map, List.length_range]; omega)]

/-- The byte positions wrap. The number of gaps is still exact
    before the crossing of the sixteen-zero boundary. -/
theorem distance (previous last entries extra : Nat)
    (order : previous + entries ≤ last) (room : extra + last - previous - entries < 256) :
    jpegLastDistance {} {} (previous % 256 : Nat) (last % 256 : Nat) entries extra % 256 =
      ((extra + last - previous - entries : Nat) : Int) := by
  unfold jpegLastDistance
  omega

/-- info: 'Kotsubu.Spec.Jpeg.Last.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.Last.at_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_entry

/-- info: 'Kotsubu.Spec.Jpeg.Last.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.Last.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequence

/-- info: 'Kotsubu.Spec.Jpeg.Last.distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms distance

end Kotsubu.Spec.Jpeg.Last
