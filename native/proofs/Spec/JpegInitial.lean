import Spec.JpegLaneList
import Spec.JpegRefinement

/-! # The first two DC changes in a progressive scan

The two levels may belong to different components with the same
Huffman table. The prediction for the second need not be that for
the first. Only the position in the compressed file is shared. -/

namespace Kotsubu.Spec.Jpeg.Initial

open Places (valid bitsAt)
open WalkFollowed.Parallel.Listed (difference)
open Refinement (Aligned)

variable {dc : Code} {data : File} {s : Scan} {p q : Int} {a b x y : Cursor}

/-- Length of the Huffman code followed by the bits of its value. -/
def used (dc : Code) (data : File) (bit : Nat) :=
  let key := bitsAt data bit 16
  let n := Places.length dc key
  n + Places.value dc key n

/-- `first` returns a signed change, with the shift already applied. -/
def read (s : Scan) (dc : Code) (data : File) (p : Int) (c : Cursor) : Cursor :=
  let d := difference dc data c.bit * 2 ^ s.low
  { c with bit := c.bit + used dc data c.bit }.put (p + d)

theorem one (code : valid dc) (done : s.firstDc dc data p a = .ok x) :
    x = read s dc data p a ∧ s.fits (p + difference dc data a.bit * 2 ^ s.low) := by
  unfold Scan.firstDc at done
  cases hd : dc.decode data a.bit with
  | error e => simp [hd, bind, Except.bind] at done
  | ok found =>
    obtain ⟨size, stop⟩ := found
    obtain ⟨_, atStop, width⟩ := Places.codes dc data a.bit size stop code hd
    cases hb : highBits data stop size with
    | error e => simp [hd, hb, bind, Except.bind] at done
    | ok value =>
      have field := Places.highBits_eq data stop size value hb
      simp only [hd, hb, bind, Except.bind, rule] at done
      by_cases ok : s.fits (p + extend value size * 2 ^ s.low)
      · simp only [ok, ite_true, pure, Except.pure, Except.ok.injEq] at done
        simp only [read, difference, used, ← width, ← Nat.add_assoc, ← atStop, field]
        exact ⟨done.symm, ok⟩
      · simp [ok] at done

theorem aligned (code : valid dc) (base : Aligned p s.low)
    (done : s.firstDc dc data p a = .ok x) :
    x = read s dc data p a ∧ Aligned (p + difference dc data a.bit * 2 ^ s.low) s.low :=
  ⟨(one code done).1, Refinement.initial base _⟩

/-- The fit test has slack below the lower bound. The level is a
    multiple of the scale, so that slack never admits an extra value. -/
theorem bound (sample : s.bits ≤ 12) (scale : s.low ≤ 13)
    (grid : Aligned p s.low) (ok : s.fits p) : -16384 ≤ p ∧ p < 16384 := by
  have top : (2 : Int) ^ (s.bits + 2) ≤ 16384 := by
    have h : (2 : Nat) ^ (s.bits + 2) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show (2 : Int) ^ (s.bits + 2) = ((2 ^ (s.bits + 2) : Nat) : Int) by simp]
    omega
  simp only [Scan.fits, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine ⟨?_, by omega⟩
  obtain ⟨q, rfl⟩ := grid
  let bottom := -(2 : Int) ^ (14 - s.low)
  have edge : bottom * 2 ^ s.low = -16384 := by
    unfold bottom
    rw [Int.neg_mul, ← Int.pow_add, Nat.sub_add_cancel (show s.low ≤ 14 by omega)]
    decide
  have positive : (0 : Int) ≤ 2 ^ s.low := Int.pow_nonneg (by decide)
  by_cases higher : bottom ≤ q
  · rw [← edge]
    exact Int.mul_le_mul_of_nonneg_right higher positive
  · have tooSmall := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ bottom by omega) positive
    rw [Int.add_mul, Int.one_mul, edge] at tooSmall
    omega

/-- Even the difference of the most distant two valid levels fits
    into the signed halfword returned by the long as well as the short
    path. A valid predictor may be negative. -/
theorem signed (sample : s.bits ≤ 12) (scale : s.low ≤ 13)
    (code : valid dc) (grid : Aligned p s.low) (base : s.fits p)
    (done : s.firstDc dc data p a = .ok x) :
    let d := difference dc data a.bit * 2 ^ s.low
    Int.bmod d 65536 = d := by
  have before := bound sample scale grid base
  have after := bound sample scale (aligned code grid done).2 (one code done).2
  dsimp only
  rw [Int.bmod_eq_of_le] <;> omega

/-- Both fields fit as signed twelve-bit differences before scaling. -/
theorem short {i : Nat} (few : used dc data i ≤ 11) :
    -2048 ≤ difference dc data i ∧ difference dc data i < 2048 := by
  let n := Places.length dc (bitsAt data i 16)
  let width := Places.value dc (bitsAt data i 16) n
  change n + width ≤ 11 at few
  have upper : (2 : Nat) ^ width ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have small := Places.bitsAt_small data (i + n) width
  change -2048 ≤ extend (bitsAt data (i + n) width) width ∧
    extend (bitsAt data (i + n) width) width < 2048
  have cast : (2 : Int) ^ width = ((2 ^ width : Nat) : Int) := by simp
  unfold extend
  rw [cast]
  split <;> omega

def digits (z : Int) := (z % 4096).toNat

/-- In `pair_table` the changes occupy bits [20,32) and [8,20).
    The sum of the two lengths occupies the bottom six bits. -/
def pack (u v : Int) (n : Nat) := digits u * 1048576 + digits v * 256 + n

def get (word scale : Nat) : Int :=
  Int.bmod (((word / scale % 4096 : Nat) : Int)) 4096

theorem value {z : Int} (range : -2048 ≤ z ∧ z < 2048) :
    Int.bmod (digits z : Int) 4096 = z := by
  have num : (digits z : Int) = z % (4096 : Nat) := by unfold digits; omega
  rw [num, Int.emod_bmod, Int.bmod_eq_of_le] <;> omega

theorem unpack {u v : Int} {n : Nat} (room : n ≤ 11)
    (first : -2048 ≤ u ∧ u < 2048) (next : -2048 ≤ v ∧ v < 2048) :
    let word := pack u v n
    word < 2 ^ 32 ∧ word % 64 = n ∧ get word 1048576 = u ∧ get word 256 = v := by
  have left : digits u < 4096 := by unfold digits; omega
  have right : digits v < 4096 := by unfold digits; omega
  have high : pack u v n / 1048576 % 4096 = digits u := by unfold pack; omega
  have low : pack u v n / 256 % 4096 = digits v := by unfold pack; omega
  dsimp only [get]
  rw [high, low, value first, value next]
  unfold pack
  omega

/-- A zero cell asks for two ordinary reads. The second read starts
    at the bit returned by the first. For a pair the caller needs only
    the final position, as in `first_two`. -/
def two (word : Nat) (s : Scan) (dc : Code) (data : File)
    (p q : Int) (a b : Cursor) : Array Int × Cursor :=
  if word = 0 then
    let x := read s dc data p a
    (x.levels, read s dc data q { b with bit := x.bit })
  else
    let u := get word 1048576 * 2 ^ s.low
    let v := get word 256 * 2 ^ s.low
    ((a.put (p + u)).levels, { b with bit := a.bit + word % 64 }.put (q + v))

/-- For a successful pair in the scan, use either the cell packed from
    the two lookups or the ordinary path. Both give the same two arrays
    of levels and the same next bit. -/
theorem pair {word : Nat} (code : valid dc)
    (first : s.firstDc dc data p a = .ok x) (joined : b.bit = x.bit)
    (second : s.firstDc dc data q b = .ok y)
    (cell : word = 0 ∨
      used dc data a.bit + used dc data b.bit ≤ 11 ∧
      word = pack (difference dc data a.bit) (difference dc data b.bit)
        (used dc data a.bit + used dc data b.bit)) :
    two word s dc data p q a b = (x.levels, y) := by
  have hx := (one code first).1
  have hy := (one code second).1
  unfold two
  split
  · dsimp only
    rw [← hx, ← joined, hy]
  · rename_i filled
    obtain ⟨room, rfl⟩ := cell.resolve_left filled
    have small := short (show used dc data a.bit ≤ 11 by omega)
    have next := short (show used dc data b.bit ≤ 11 by omega)
    obtain ⟨_, size, left, right⟩ := unpack room small next
    have step : b.bit = a.bit + used dc data a.bit := by rw [joined, hx]; rfl
    rw [size, left, right, ← Nat.add_assoc, ← step, hx, hy]
    rfl

/-- info: 'Kotsubu.Spec.Jpeg.Initial.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one
/-- info: 'Kotsubu.Spec.Jpeg.Initial.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms aligned
/-- info: 'Kotsubu.Spec.Jpeg.Initial.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms short
/-- info: 'Kotsubu.Spec.Jpeg.Initial.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value
/-- info: 'Kotsubu.Spec.Jpeg.Initial.unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unpack
/-- info: 'Kotsubu.Spec.Jpeg.Initial.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair
/-- info: 'Kotsubu.Spec.Jpeg.Initial.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound
/-- info: 'Kotsubu.Spec.Jpeg.Initial.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed
end Kotsubu.Spec.Jpeg.Initial
