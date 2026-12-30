import Spec.JpegZeroFollowed
import Spec.JpegBand

/-! # Finding new coefficients in a later AC scan

The next zero in the list has an index in the list and a position
in the square. Their difference counts the correction bits up to
that zero. A single sign bit, when present, is already behind us. -/

namespace Kotsubu.Spec.Jpeg.Zeros
open ZeroFollowed

variable {mask fuel zeros skipped taken all : Nat} {c out : Cursor} {s : Scan} {data : File}

/-- List only places in this band that were still empty before the scan. -/
def places (mask first stop : Nat) : List Nat :=
  (List.range' first (stop - first)).filter fun i => !mask.testBit i

theorem next {i stop : Nat} (more : i < stop) :
    places mask i stop =
      if mask.testBit i then places mask (i + 1) stop else i :: places mask (i + 1) stop := by
  unfold places
  rw [show stop - i = stop - (i + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  cases mask.testBit i <;> simp

/-- Only the unread part needs to match the original mask. -/
def Ahead (s : Scan) (mask : Nat) (c : Cursor) : Prop :=
  ∀ i, c.k ≤ i → i ≤ s.last → (mask.testBit i = true ↔ c.levels[i]! ≠ 0)

theorem start (last : s.last < 64) (fromPos : s.first ≤ c.k)
    (known : Band.Known s c.levels mask) : Ahead s mask c := by
  intro i there inBand
  rw [known i (by omega), Band.wave]
  simp only [show s.first ≤ i from Nat.le_trans fromPos there, inBand, true_and]

theorem beyond (ahead : Ahead s mask c) (v : Int) :
    Ahead s mask ({ c with bit := c.bit + 1 }.put v) := by
  intro i after withinBand
  change c.k + 1 ≤ i at after
  have other : c.k ≠ i := by omega
  simpa [Cursor.put, getElem!_def, Array.getElem?_setIfInBounds, other, Ne.symm other]
    using ahead i (by omega) withinBand

/-- Every earlier position in the list is skipped. Exactly the nonzero
    positions in the intervening part of the square cost a bit. -/
theorem locate (read : s.correct data fuel zeros c = .ok out)
    (room : s.last < c.k + fuel) (inside : out.k ≤ s.last) (ahead : Ahead s mask c) :
    (places mask c.k (s.last + 1))[zeros]? = some out.k ∧
      c.bit + out.k = out.bit + c.k + zeros ∧ c.k ≤ out.k ∧ c.bit ≤ out.bit ∧ Ahead s mask out := by
  induction fuel generalizing c zeros with
  | zero =>
    simp [Scan.correct] at read
    subst out
    omega
  | succ n ih =>
    rw [Scan.correct] at read
    by_cases done : s.last < c.k
    · simp [done, pure, Except.pure] at read
      subst out
      omega
    have here := ahead c.k (Nat.le_refl _) (by omega)
    rw [next (by omega)]
    by_cases nonzero : c.levels[c.k]! ≠ 0
    · rw [ite_eq_left (here.mpr nonzero)]
      cases b : highBit data c.bit with
      | error e => simp [done, nonzero, b, bind, Except.bind] at read
      | ok digit =>
        simp [done, nonzero, b, bind, Except.bind] at read
        obtain ⟨pos, bits, k, bit, later⟩ := ih read (by simp only [Cursor.put]; omega) (beyond ahead _)
        simp only [Cursor.put] at pos bits k bit
        exact ⟨pos, by omega, by omega, by omega, later⟩
    · rw [ite_eq_right (mt here.mp nonzero)]
      cases zeros with
      | zero =>
        simp [done, nonzero, pure, Except.pure] at read
        subst out
        exact ⟨by simp, by omega, Nat.le_refl _, Nat.le_refl _, ahead⟩
      | succ r =>
        simp [done, nonzero] at read
        have later : Ahead s mask { c with k := c.k + 1 } :=
          fun i onwards h => ahead i (Nat.le_trans (Nat.le_succ _) onwards) h
        obtain ⟨pos, bits, k, bit, keep⟩ := ih read (by dsimp; omega) later
        simp only [List.getElem?_cons_succ]
        dsimp at pos bits k bit
        exact ⟨pos, by omega, by omega, bit, keep⟩

/-- The accumulated run indexes the original list. Subtracting earlier
    bits gives precisely the length of the next correction word. -/
theorem between (last : s.last < 64) (inside : out.k ≤ s.last)
    (ahead : Ahead s mask c) (read : s.correct data 64 zeros c = .ok out)
    (earlier : c.k = s.first + skipped + taken)
    (tail : (places mask s.first (s.last + 1)).drop skipped = places mask c.k (s.last + 1)) :
    let passed := jpegRunPassed {} {} skipped zeros
    let index := jpegRunIndex {} {} passed
    (places mask s.first (s.last + 1))[index.toNat]? = some out.k ∧
      jpegRunBetween {} {} out.k s.first passed taken = (out.bit : Int) - c.bit ∧
      c.bit ≤ out.bit ∧ Ahead s mask out := by
  obtain ⟨pos, bits, _, forward, later⟩ := locate read (by omega) inside ahead
  rw [← tail, List.getElem?_drop] at pos
  dsimp only [jpegRunPassed, jpegRunIndex, jpegRunBetween]
  refine ⟨?_, by omega, forward, later⟩
  rw [show ((skipped : Int) + zeros + 1 - 1).toNat = skipped + zeros by omega]
  exact pos

/-- Count the correction bits from the same mask, without inspecting
    the values of those bits. -/
def count (mask first stop : Nat) : Nat :=
  ((List.range' first (stop - first)).filter fun i => mask.testBit i).length

theorem split (mask first stop : Nat) :
    count mask first stop + (places mask first stop).length = stop - first := by
  unfold count places
  generalize stop - first = n
  induction n generalizing first with
  | zero => simp
  | succ n ih =>
    have tail := ih (first + 1)
    rw [List.range'_succ, List.filter_cons, List.filter_cons]
    cases mask.testBit first <;> simp only [Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false, List.length_cons] <;> omega

/-- The last known coefficient is occupied, so the free positions
    through that coefficient are precisely those in front of it. -/
theorem before (first last : Nat) (ordered : first ≤ last) (present : mask.testBit last = true)
    (total : count mask first (last + 1) = all) :
    jpegRunBefore {} {} last first all = ((places mask first last).length : Int) := by
  have whole := split mask first (last + 1)
  have equal : places mask first (last + 1) = places mask first last := by
    unfold places
    rw [show last + 1 - first = last - first + 1 by omega, List.range'_concat]
    simp [Nat.add_sub_of_le ordered, present]
  rw [equal] at whole
  unfold jpegRunBefore
  omega

/-- Once there are no more new levels, the remaining digits go to
    the nonzero levels through the end of the band. -/
theorem rest (read : s.correct data fuel zeros c = .ok out)
    (room : s.last < c.k + fuel) (enough : s.last < c.k + zeros)
    (startIn : c.k ≤ s.last + 1) (ahead : Ahead s mask c) :
    out.k = s.last + 1 ∧ out.bit + (places mask c.k (s.last + 1)).length =
      c.bit + (s.last + 1 - c.k) := by
  induction fuel generalizing c zeros with
  | zero =>
    simp [Scan.correct] at read
    subst out
    have equal : c.k = s.last + 1 := by omega
    simp [places, equal]
  | succ n ih =>
    rw [Scan.correct] at read
    by_cases done : s.last < c.k
    · simp [done, pure, Except.pure] at read
      subst out
      have equal : c.k = s.last + 1 := by omega
      simp [places, equal]
    have here := ahead c.k (Nat.le_refl _) (by omega)
    rw [next (by omega)]
    by_cases nonzero : c.levels[c.k]! ≠ 0
    · rw [ite_eq_left (here.mpr nonzero)]
      cases b : highBit data c.bit with
      | error e => simp [done, nonzero, b, bind, Except.bind] at read
      | ok digit =>
        simp [done, nonzero, b, bind, Except.bind] at read
        obtain ⟨endPos, bits⟩ := ih read (by simp only [Cursor.put]; omega)
          (by simp only [Cursor.put]; omega) (by simp only [Cursor.put]; omega) (beyond ahead _)
        simp only [Cursor.put] at bits
        exact ⟨endPos, by omega⟩
    · have more : zeros ≠ 0 := by omega
      rw [ite_eq_right (mt here.mp nonzero), List.length_cons]
      simp [done, nonzero, more] at read
      have later : Ahead s mask { c with k := c.k + 1 } :=
        fun i onwards h => ahead i (Nat.le_trans (Nat.le_succ _) onwards) h
      obtain ⟨endPos, bits⟩ := ih read (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) later
      dsimp at bits
      exact ⟨endPos, by omega⟩

theorem finish (read : s.correct data 64 64 c = .ok out)
    (last : s.last < 64) (startIn : c.k ≤ s.last + 1) (ahead : Ahead s mask c)
    (earlier : c.k = s.first + skipped + taken)
    (tail : (places mask s.first (s.last + 1)).drop skipped = places mask c.k (s.last + 1))
    (total : count mask s.first (s.last + 1) = all)
    (passed : skipped ≤ (places mask s.first (s.last + 1)).length) :
    out.k = s.last + 1 ∧ jpegRunLeft {} {} all taken = (out.bit : Int) - c.bit := by
  obtain ⟨endPos, bits⟩ := rest read (by omega) (by omega) startIn ahead
  rw [← tail, List.length_drop] at bits
  have partition := split mask s.first (s.last + 1)
  exact ⟨endPos, by unfold jpegRunLeft; omega⟩

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beyond

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms locate

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms between

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms before

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest

/-- info: 'Kotsubu.Spec.Jpeg.Zeros.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish
end Kotsubu.Spec.Jpeg.Zeros
