import Spec.JpegPlaces

/-! # The first scan of a JPEG band of AC levels

One table entry can stand for a coefficient, a run of sixteen zeros,
an end of band, or two successive codes. Reading two codes together
is allowed only when the second belongs to this block. -/

namespace Kotsubu.Spec.Jpeg.Rough
open Places (valid bitsAt highBits_eq)

variable {s : Scan} {ac : Code} {data : File} {c out : Cursor} {fuel : Nat}

/-- The coefficient fits in the signed halfword of an entry, including
    the shift by the number of low bits that are still to come. -/
theorem signed {digit size low : Nat} (field : digit < 2 ^ size)
    (width : size + low ≤ 14) :
    Int.bmod (extend digit size * 2 ^ low) 65536 = extend digit size * 2 ^ low := by
  have small : -(2 : Int) ^ size ≤ extend digit size ∧ extend digit size < (2 : Int) ^ size := by
    unfold extend
    have : (2 : Int) ^ size = ((2 ^ size : Nat) : Int) := by simp
    split <;> omega
  have pos : (0 : Int) ≤ 2 ^ low := Int.pow_nonneg (by decide)
  have above := Int.mul_le_mul_of_nonneg_right small.1 pos
  have below := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt small.2) pos
  rw [Int.neg_mul, ← Int.pow_add] at above
  rw [← Int.pow_add] at below
  have limit : (2 : Int) ^ (size + low) ≤ 16384 := by
    have bound : (2 : Nat) ^ (size + low) ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) width
    rw [show (2 : Int) ^ (size + low) = ((2 ^ (size + low) : Nat) : Int) by simp]
    omega
  rw [Int.bmod_eq_of_le] <;> omega

/-- Read one entry by the first sixteen bits and the indicated suffix.
    A common end includes this block. A run without a value changes
    only the position. -/
def entry (s : Scan) (ac : Code) (data : File) (c : Cursor) : Cursor :=
  let key := bitsAt data c.bit 16
  let n := Places.length ac key
  let token := Places.value ac key n
  let pos := c.bit + n
  let run := token / 16
  let size := token % 16
  if size = 0 then
    if run < 15 then { c with bit := pos + run, ends := 2 ^ run + bitsAt data pos run }
    else { c with bit := pos, k := c.k + 16 }
  else
    let level := Int.bmod (extend (bitsAt data pos size) size * 2 ^ s.low) 65536
    { c with bit := pos + size, k := c.k + run }.put level

theorem one (table : valid ac) (sample : s.bits ≤ 12)
    (read : s.firstAc ac data c = .ok out) :
    entry s ac data c = out := by
  unfold Scan.firstAc at read
  cases hit : ac.decode data c.bit with
  | error e => simp [hit, bind, Except.bind] at read
  | ok pair =>
    obtain ⟨token, pos⟩ := pair
    obtain ⟨_, stop, code⟩ := Places.codes ac data c.bit token pos table hit
    simp only [hit, bind, Except.bind] at read
    dsimp only [entry]
    rw [← code, ← stop]
    by_cases empty : token % 16 = 0
    · rw [ite_eq_left empty] at read ⊢
      by_cases common : token / 16 < 15
      · rw [ite_eq_left common] at read ⊢
        unfold Scan.endOfBand rule at read
        split at read
        · cases got : highBits data pos (token / 16) with
          | error e => simp [got, bind, Except.bind] at read
          | ok v =>
            rw [highBits_eq data pos _ v got]
            simpa [got, bind, Except.bind, pure, Except.pure] using read
        · simp [bind, Except.bind] at read
      · rw [ite_eq_right common] at read ⊢
        by_cases room : c.k + 16 ≤ s.last
        · simpa [room, rule, bind, Except.bind, pure, Except.pure] using read
        · simp [room, rule] at read
    · rw [ite_eq_right empty] at read ⊢
      by_cases width : token % 16 + s.low ≤ s.bits + 2
      · by_cases place : c.k + token / 16 ≤ s.last
        · cases got : highBits data pos (token % 16) with
          | error e => simp [width, place, rule, got] at read
          | ok v =>
            rw [signed (Places.bitsAt_small _ _ _) (by omega), highBits_eq data pos _ v got]
            simpa [width, place, rule, got, bind, Except.bind, pure, Except.pure] using read
        · simp [width, place, rule] at read
      · simp [width, rule] at read

def stopped (s : Scan) (c : Cursor) := s.last < c.k ∨ 0 < c.ends
instance (s : Scan) (c : Cursor) : Decidable (stopped s c) := by unfold stopped; infer_instance

/-- A table can choose either grouping at each position in the data.
    In particular no end code for the next square may be consumed here. -/
def grouped (s : Scan) (ac : Code) (data : File) (pair : Nat → Bool) : Nat → Cursor → Cursor
  | 0, c => c
  | 1, c => if stopped s c then c else entry s ac data c
  | n + 2, c =>
    if stopped s c then c
    else
      let d := entry s ac data c
      if pair c.bit ∧ ¬stopped s d then grouped s ac data pair n (entry s ac data d)
      else grouped s ac data pair (n + 1) d

theorem more (table : valid ac) (sample : s.bits ≤ 12) (active : ¬stopped s c)
    (read : s.codes (s.firstAc ac data) (fuel + 1) c = .ok out) :
    s.codes (s.firstAc ac data) fuel (entry s ac data c) = .ok out := by
  unfold stopped at active
  rw [Scan.codes, ite_eq_right active] at read
  cases got : s.firstAc ac data c with
  | error e => simp [got, bind, Except.bind] at read
  | ok d =>
    rw [one table sample got]
    simpa [got, bind, Except.bind] using read

theorem groups (table : valid ac) (sample : s.bits ≤ 12)
    (read : s.codes (s.firstAc ac data) fuel c = .ok out) (pair : Nat → Bool) :
    grouped s ac data pair fuel c = out := by
  induction fuel using Nat.strongRecOn generalizing c with
  | ind fuel ih =>
    cases fuel with
    | zero => simpa [grouped, Scan.codes] using read
    | succ n =>
      by_cases stop : stopped s c
      · rw [Scan.codes, ite_eq_left (show s.last < c.k ∨ 0 < c.ends from stop)] at read
        cases n <;> simpa [grouped, stop] using read
      have rest := more table sample stop read
      cases n with
      | zero => simpa [Scan.codes, grouped, stop] using rest
      | succ k =>
        rw [grouped, ite_eq_right stop]
        dsimp only
        split
        · next join => exact ih k (by omega) (more table sample join.2 rest)
        · exact ih (k + 1) (by omega) rest

/-- The list of groups returns the same levels and bit position as
    the file definition and passes only the remaining common end on. -/
theorem block {p : Part} (table : valid p.ac) (sample : s.bits ≤ 12)
    (band : 0 < s.first) (initial : s.high = 0)
    (read : s.square p data 0 c = .ok out) (pair : Nat → Bool) :
    let r := grouped s p.ac data pair 64 c
    { r with ends := r.ends - 1 } = out := by
  unfold Scan.square at read
  cases pass : s.codes (s.firstAc p.ac data) 64 c with
  | error e => simp [band, initial, bind, Except.bind, pure, Except.pure, pass] at read
  | ok r =>
    simp only [groups table sample pass pair]
    simpa [band, initial, bind, Except.bind, pure, Except.pure, pass] using read

/-- info: 'Kotsubu.Spec.Jpeg.Rough.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed

/-- info: 'Kotsubu.Spec.Jpeg.Rough.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.Rough.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms more

/-- info: 'Kotsubu.Spec.Jpeg.Rough.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groups

/-- info: 'Kotsubu.Spec.Jpeg.Rough.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block
end Kotsubu.Spec.Jpeg.Rough
