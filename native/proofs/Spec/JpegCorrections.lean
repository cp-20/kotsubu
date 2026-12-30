import Spec.JpegAcFollowed
import Spec.JpegRefinement

/-! # Corrections to the AC levels of a progressive JPEG

One application of `Scan.correct` copies a string of bits from the
entropy data. Each nonzero level gets one such bit, from the front of
the word, whether or not any zero precedes it. A new nonzero level
has a sign of its own, before these bits. -/

namespace Kotsubu.Spec.Jpeg.Corrections

open AcFollowed Places

variable {s : Scan} {data : File} {word start used most zeros : Nat} {c out : Cursor}

def bit (word rank : Nat) : Nat := word / 2 ^ (63 - rank) % 2

/-- A positive correction bit always increases magnitude. -/
theorem signed {level : Int} (nonzero : level ≠ 0) (one : Int) {digit : Nat} (small : digit < 2) :
    jpegCorrect {} {} level digit one = level + level.sign * (digit * one) := by
  rcases show digit = 0 ∨ digit = 1 by omega with h | h <;> subst digit
  · simp [jpegCorrect]
  by_cases neg : level < 0
  · simp [jpegCorrect, neg, Int.sign_eq_neg_one_of_neg neg]
  · have pos : 0 < level := by omega
    simp [jpegCorrect, neg, Int.sign_eq_one_of_pos pos]

/-- How the levels look once the word has been collected. `start` is
    the file position of its leading bit, after any sign bit. -/
def applyWord (s : Scan) (word start : Nat) : Nat → Nat → Cursor → Cursor
  | 0, _, c => c
  | fuel + 1, zeros, c =>
    let level := c.levels[c.k]!
    if s.last < c.k then c
    else if level ≠ 0 then
      let digit := bit word (c.bit - start)
      let value := jpegCorrect {} {} level digit (2 ^ s.low)
      applyWord s word start fuel zeros ({ c with bit := c.bit + 1 }.put value)
    else if zeros = 0 then c
    else applyWord s word start fuel (zeros - 1) { c with k := c.k + 1 }

theorem forward (read : s.correct data most zeros c = .ok out) : c.bit ≤ out.bit := by
  induction most generalizing c zeros with
  | zero => simp [Scan.correct] at read; exact read ▸ Nat.le_refl _
  | succ fuel ih =>
    rw [Scan.correct] at read
    by_cases done : s.last < c.k
    · simp [done, pure, Except.pure] at read; exact read ▸ Nat.le_refl _
    by_cases nonzero : c.levels[c.k]! ≠ 0
    · cases b : highBit data c.bit with
      | error e => simp [done, nonzero, b, bind, Except.bind] at read
      | ok digit =>
        simp [done, nonzero, b, bind, Except.bind] at read
        exact Nat.le_trans (Nat.le_succ _) (ih read)
    · by_cases skip : zeros = 0
      · simp [done, nonzero, skip, pure, Except.pure] at read; exact read ▸ Nat.le_refl _
      · simp [done, nonzero, skip] at read
        exact ih (c := { c with k := c.k + 1 }) read

/-- Compare the whole run, including sections with no new bit. The
    actual number read bounds the word, not the number of levels. -/
theorem corrected (room : used ≤ 64)
    (front : word / 2 ^ (64 - used) = bitsAt data start used)
    (here : start ≤ c.bit) (enough : out.bit ≤ start + used)
    (read : s.correct data most zeros c = .ok out) :
    applyWord s word start most zeros c = out := by
  induction most generalizing c zeros with
  | zero => simpa [Scan.correct, applyWord] using read
  | succ fuel ih =>
    rw [Scan.correct] at read
    rw [applyWord]
    by_cases done : s.last < c.k
    · simpa [done, pure, Except.pure] using read
    by_cases nonzero : c.levels[c.k]! ≠ 0
    · cases b : highBit data c.bit with
      | error e => simp [done, nonzero, b, bind, Except.bind] at read
      | ok digit =>
        simp [done, nonzero, b, bind, Except.bind] at read
        have later : c.bit + 1 ≤ out.bit := forward read
        have pos : start + (c.bit - start) = c.bit := by omega
        have matched : bit word (c.bit - start) = digit :=
          Refinement.selected room (by omega) front (by rw [pos]; exact b)
        have small : digit < 2 := by unfold bit at matched; omega
        simp only [done, ite_false, matched, signed nonzero _ small]
        rw [ite_eq_left nonzero]
        exact ih (Nat.le_trans here (Nat.le_succ _)) read
    · by_cases skip : zeros = 0
      · simpa [done, nonzero, skip, pure, Except.pure] using read
      · simp [done, nonzero, skip] at read ⊢
        exact ih (c := { c with k := c.k + 1 }) here read

/-- The sign precedes the corrections. A zero sign bit denotes a negative level. -/
theorem fresh {digit : Nat} (small : digit < 2) (low : Nat) :
    jpegBegin {} {} (if digit = 0 then 1 else 0) (2 ^ low) = extend digit 1 * 2 ^ low := by
  rcases show digit = 0 ∨ digit = 1 by omega with h | h <;> subst digit <;>
    simp [jpegBegin, extend]

theorem within (data : File) (start n : Nat) : bitsAt data start n < 2 ^ n := by
  induction n with
  | zero => simp [bitsAt]
  | succ n ih =>
    have digit := bit_small data (start + n)
    rw [bitsAt, Nat.pow_succ]
    omega

/-- A later AC code with a sign bit first skips its zeros and updates
    all intervening levels. The new level is placed after that run. -/
theorem emit {code : Code} {token pos sign : Nat}
    (hit : code.decode data c.bit = .ok (token, pos)) (one : token % 16 = 1)
    (scale : 1 + s.low ≤ s.bits + 2) (digit : highBits data pos 1 = .ok sign)
    (run : s.correct data 64 (token / 16) { c with bit := pos + 1 } = .ok out)
    (place : out.k ≤ s.last) (room : used ≤ 64)
    (front : word / 2 ^ (64 - used) = bitsAt data (pos + 1) used)
    (enough : out.bit ≤ pos + 1 + used) :
    let prior := applyWord s word (pos + 1) 64 (token / 16) { c with bit := pos + 1 }
    s.laterAc code data c =
      .ok (prior.put (jpegBegin {} {} (if sign = 0 then 1 else 0) (2 ^ s.low))) := by
  have small := within data pos 1
  rw [highBits_eq data pos 1 sign digit] at small
  have same := corrected room front (Nat.le_refl _) enough run
  simp [Scan.laterAc, hit, one, scale, rule, digit, place, run, same, fresh small,
    bind, Except.bind, pure, Except.pure]

/-- With code F0, the sixteenth unoccupied place is left zero.
    Corrections on the way still move the cursor. -/
theorem sixteen {code : Code} {pos : Nat}
    (hit : code.decode data c.bit = .ok (240, pos))
    (run : s.correct data 64 15 { c with bit := pos } = .ok out)
    (place : out.k < s.last) (room : used ≤ 64)
    (front : word / 2 ^ (64 - used) = bitsAt data pos used)
    (enough : out.bit ≤ pos + used) :
    s.laterAc code data c =
      .ok ((applyWord s word pos 64 15 { c with bit := pos }).put 0) := by
  have same := corrected room front (Nat.le_refl _) enough run
  simp [Scan.laterAc, hit, rule, place, Nat.le_of_lt place, run, same,
    highBits, extend, bind, Except.bind, pure, Except.pure]

/-- Each common end includes the current square. -/
theorem band {n : Nat} (width : n ≤ 15) (read : s.endOfBand data n c = .ok out) :
    out = { c with bit := c.bit + n, ends := jpegBand {} {} n (bitsAt data c.bit n) } := by
  unfold Scan.endOfBand rule at read
  split at read
  · cases got : highBits data c.bit n with
    | error e => simp [got, bind, Except.bind] at read
    | ok v =>
      have limit := within data c.bit n
      have power : 2 ^ n ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) width
      have bits := highBits_eq data c.bit n v got
      simp [got, bind, Except.bind, pure, Except.pure] at read
      subst out
      unfold jpegBand
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (show 2 ^ n < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show 2 ^ n + bitsAt data c.bit n < 2 ^ 32 by omega), bits]
  · simp [bind, Except.bind] at read

/-- info: 'Kotsubu.Spec.Jpeg.Corrections.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrected

/-- info: 'Kotsubu.Spec.Jpeg.Corrections.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emit

/-- info: 'Kotsubu.Spec.Jpeg.Corrections.sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sixteen

/-- info: 'Kotsubu.Spec.Jpeg.Corrections.band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms band

end Kotsubu.Spec.Jpeg.Corrections
