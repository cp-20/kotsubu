import Spec.JpegSquares

/-! # From the strengths of the JPEG writer to the limits that JpegSquares.lean needs

The transform of the writer gives a strength with 16 bits for each wave. The writer divides it by the step with two
products, and decides which levels are left out. Here is the same calculation with whole numbers. `written_keeps` proves that
its result keeps all limits, for every quality and all strengths.

What a machine checks about the code itself:
- z3: the compiled code gives these levels (`jpeg_divided` and `jpeg_written` in native/test/formulas.mjs, with the terms of Terms.lean), and
  its strengths are as precise as `precise` says (`jpeg_strengths` there, with the patterns of `cosines`).
- native/test/readers/jpeg-limits.mjs: the tables of the writer are those of `divisionOf`, for all qualities. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares

/-- The strengths of the writer are larger than waves by these factors: ACROSS and DOWN in jpeg-writer.c -/
def acrossExact : Array Rat := #[32, 33.6683264, 24.4917396714, 33.6683264, 32, 33.6683264, 24.4917396714, 33.6683264]
def downExact : Array Rat := #[1, 1.0195911582, 0.7653668647, 1.0814397330, 1, 1.0814397330, 0.7653668647, 1.0195911582]
def larger (k : Nat) : Rat := acrossExact[k % 8]! * downExact[k / 8]!

/-- So far can the strength of a wave be from the exact one: for waves 2 and 6 across, and for all others -/
def precise (k : Nat) : Rat :=
  let down := (#[0, 1, 2, 3, 0, 3, 2, 1] : Array Nat)[k / 8]!
  let all : Array Rat := if k % 4 = 2 then #[0.081, 0.193, 0.144, 0.163] else #[0.065, 0.187, 0.126, 0.156]
  all[down]!

/-- The nearest number that fits in 16 bits -/
def saturated (x : Int) : Int := max (-32768) (min x 32767)

/-- A product with a factor of 16 bits, rounded: `times` in simd.h -/
def times (a b : Int) : Int := saturated ((a * b + 16384) >>> 15)

/-- What a division knows about a wave -/
structure Division where
  factor : Nat → Int
  shift : Nat → Int
  none : Nat → Int
  weak : Nat → Int

/-- The first quotient, which decides whether a level is left out -/
def Division.quotient (d : Division) (strength : Nat → Int) (k : Nat) : Int := times (strength k) (d.factor k)

def Division.level (d : Division) (strength : Nat → Int) (k : Nat) : Int := times (d.quotient strength k) (d.shift k)

/-- Is the wave larger than what is left out? The mean has its own place in the file. -/
def Division.some (d : Division) (strength : Nat → Int) (k : Nat) : Bool := k ≠ 0 && d.none k < (d.quotient strength k).natAbs

/-- Level i in the order of the file is there. A weak one only stays if one of the two levels before or behind it is not left out. -/
def Division.stays (d : Division) (strength : Nat → Int) (i : Nat) : Bool :=
  d.some strength places[i]! && (d.weak places[i]! < (d.quotient strength places[i]!).natAbs ||
    2 ≤ i && d.some strength places[i - 2]! || 1 ≤ i && d.some strength places[i - 1]! ||
    i < 63 && d.some strength places[i + 1]! || i < 62 && d.some strength places[i + 2]!)

/-- `prepare_division()`: 2^14 is the most that a factor can be larger -/
def more (step : Nat) (larger : Rat) : Nat := min 14 (32767.5 / 32768 * (larger * step)).floor.toNat.log2

def divisionOf (quality : Nat) (color : Bool) : Division :=
  let step k := (jpegSteps quality color)[k]!
  let bits k := more (step k) (larger k)
  let up k alone := limit (step k) (own k) (most (leftOut quality color) (step k) (standardSteps quality color)[k]!) 0 alone
  { factor := fun k => (32768 * 2 ^ bits k / (larger k * step k) + 1 / 2).floor
    shift := fun k => 2 ^ (15 - bits k)
    none := fun k => (up k false * 2 ^ bits k).floor
    weak := fun k => (up k true * 2 ^ bits k).floor }

/- ---- One wave ---- -/

theorem floor_near (x : Rat) : (x.floor : Rat) ≤ x ∧ x < x.floor + 1 := by
  constructor
  · exact Rat.floor_le x
  · have := Rat.lt_floor_add_one x
    rwa [Rat.intCast_add] at this

theorem floor_more {x y : Rat} (h : x ≤ y) : x.floor ≤ y.floor := Rat.le_floor_iff.mpr (Rat.le_trans (Rat.floor_le x) h)

theorem cast_power (n : Nat) : ((2 ^ n : Nat) : Rat) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, Rat.natCast_mul, ih, Rat.pow_succ]; rfl

theorem power_positive (n : Nat) : 0 < (2 : Rat) ^ n := by
  rw [← cast_power]
  exact Rat.natCast_pos.mpr (Nat.two_pow_pos n)

theorem cast_power_int (n : Nat) : (((2 : Int) ^ n : Int) : Rat) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, Rat.intCast_mul, ih, Rat.pow_succ]; rfl

theorem cast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ b := Rat.intCast_le_intCast.mpr h

/-- Every product of ours fits in 16 bits. -/
theorem times_eq {a b : Int} (low : -32768 ≤ a) (high : a ≤ 32768) (positive : 0 ≤ b) (most : b ≤ 32768) (one : a ≤ 32767 ∨ b ≤ 32767) :
    times a b = (a * b + 16384) / 32768 := by
  have below := Int.mul_nonneg (show 0 ≤ a + 32768 by omega) positive
  rw [Int.add_mul] at below
  have above : a * b ≤ 32767 * 32768 := by
    rcases one with one | one
    · have := Int.mul_nonneg (show 0 ≤ 32767 - a by omega) positive
      rw [Int.sub_mul] at this
      omega
    · have := Int.mul_nonneg (show 0 ≤ 32768 - a by omega) positive
      rw [Int.sub_mul] at this
      omega
  unfold times
  rw [show (a * b + 16384) >>> 15 = (a * b + 16384) / 32768 by rw [Int.shiftRight_eq_div_pow]; rfl]
  unfold saturated
  omega

theorem times_range (a b : Int) : -32768 ≤ times a b ∧ times a b ≤ 32767 := by unfold times saturated; omega

theorem times_near {a b : Int} (low : -32768 ≤ a) (high : a ≤ 32768) (positive : 0 ≤ b) (most : b ≤ 32768) (one : a ≤ 32767 ∨ b ≤ 32767) : 2 * size ((times a b : Int) - (a : Rat) * b / 32768) ≤ 1 := by
  have down : 32768 * times a b ≤ a * b + 16384 := by rw [times_eq low high positive most one]; omega
  have up : a * b + 16384 ≤ 32768 * times a b + 32768 := by rw [times_eq low high positive most one]; omega
  have low := cast_le down
  have high := cast_le up
  simp only [Rat.intCast_mul, Rat.intCast_add] at low high
  rw [show ((32768 : Int) : Rat) = 32768 from rfl, show ((16384 : Int) : Rat) = 16384 from rfl] at low high
  unfold size
  grind

/-- All that a proof needs to know about the tables for a wave: p is how much larger the first quotient is. -/
structure Fits (larger : Rat) (step : Nat) (p : Rat) (factor shift : Int) : Prop where
  large : 18 ≤ larger
  least : 1 ≤ step
  some : 2 ≤ p
  below : p ≤ larger * step
  above : larger * step ≤ 2.0002 * p
  factor_range : 0 ≤ factor ∧ factor ≤ 32768
  factor : 2 * size (factor - 32768 * p / (larger * step)) ≤ 1
  shift : shift * p = 32768

theorem size_le {x y : Rat} : size x ≤ y ↔ x ≤ y ∧ -x ≤ y := by unfold size; grind

theorem div_le {a b c : Rat} (h : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  have back : a / b * b = a := by grind
  constructor
  · intro less
    have := Rat.mul_le_mul_of_nonneg_right less (Rat.le_of_lt h)
    grind
  · intro less
    exact Rat.le_of_mul_le_mul_right (by rw [back]; exact less) h

/-- The first quotient is at most one unit off. -/
theorem quotient_near {l p : Rat} {step : Nat} {factor shift strength : Int} (f : Fits l step p factor shift) (range : -32768 ≤ strength ∧ strength ≤ 32767) :
    size ((times strength factor : Int) - p * strength / (l * step)) ≤ 1 := by
  have near := times_near range.1 (by omega) f.factor_range.1 f.factor_range.2 (.inl range.2)
  have h : size (strength : Rat) ≤ 32768 := by
    have a := cast_le range.1
    have b := cast_le range.2
    rw [show ((-32768 : Int) : Rat) = -32768 from rfl] at a
    rw [show ((32767 : Int) : Rat) = 32767 from rfl] at b
    rw [size_le]; grind
  have positive : 0 < l * step := by have := f.some; have := f.below; grind
  have off := f.factor
  generalize hx : (factor : Rat) - 32768 * p / (l * step) = x at off
  have : (factor : Rat) = 32768 * p / (l * step) + x := by grind
  rw [this] at near
  rw [show (strength : Rat) * (32768 * p / (l * step) + x) / 32768 = p * strength / (l * step) + strength * x / 32768 by grind] at near
  have product : size ((strength : Rat) * x) ≤ 16384 := by
    rw [size_le] at h
    have hx : x ≤ 1 / 2 ∧ -x ≤ 1 / 2 := by unfold size at off; grind
    have a := Rat.mul_nonneg (show 0 ≤ 32768 - (strength : Rat) by grind) (show 0 ≤ 1 / 2 - x by grind)
    have b := Rat.mul_nonneg (show 0 ≤ 32768 - (strength : Rat) by grind) (show 0 ≤ 1 / 2 + x by grind)
    have c := Rat.mul_nonneg (show 0 ≤ 32768 + (strength : Rat) by grind) (show 0 ≤ 1 / 2 - x by grind)
    have d := Rat.mul_nonneg (show 0 ≤ 32768 + (strength : Rat) by grind) (show 0 ≤ 1 / 2 + x by grind)
    rw [size_le]
    grind
  rw [size_le] at product
  unfold size at near
  rw [size_le]
  grind

/-- One unit of the first quotient, as a strength of T.81 -/
theorem unit_small {l p : Rat} {step : Nat} {factor shift : Int} (f : Fits l step p factor shift) : step / p ≤ 2.0002 / l := by
  have large := f.large; have some := f.some; have above := f.above
  rw [div_le (by grind)]
  refine Rat.le_of_mul_le_mul_right (c := l) ?_ (by grind)
  rw [show 2.0002 / l * p * l = 2.0002 * p by grind]
  grind

/-- What one wave needs: `large` says whether the first quotient is above `up` parts of a step. -/
theorem wave_right {l p up : Rat} {step : Nat} {factor shift strength : Int} (f : Fits l step p factor shift) (range : -32768 ≤ strength ∧ strength ≤ 32767) (half : 1 / 2 ≤ up) :
    size (times (times strength factor) shift * step - strength / l) ≤ step / 2 + 2.0002 / l ∧
    ((times strength factor).natAbs ≤ (up * p).floor → size (strength / l) ≤ up * step + 2.0002 / l) ∧
    ((up * p).floor < (times strength factor).natAbs → step / 2 - 2.0002 / l ≤ size (strength / l)) := by
  have near := quotient_near f range
  have small := unit_small f
  have shifts : 0 ≤ shift ∧ shift ≤ 32767 := by
    have s := f.shift
    have two := f.some
    have positive : 0 < p := by grind
    have a : (0 : Rat) < shift := by
      rcases Rat.not_le.mp (fun h : (shift : Rat) ≤ 0 => by
        have := Rat.mul_nonneg (show 0 ≤ -(shift : Rat) by grind) (Rat.le_of_lt positive); grind) with h
      exact h
    have b : (shift : Rat) ≤ 16384 := by
      have := Rat.mul_nonneg (Rat.le_of_lt a) (show 0 ≤ p - 2 by grind)
      grind
    have a : ((0 : Int) : Rat) ≤ shift := Rat.le_of_lt a
    have b : (shift : Rat) ≤ ((16384 : Int) : Rat) := b
    have := Rat.intCast_le_intCast.mp a
    have := Rat.intCast_le_intCast.mp b
    omega
  have second := times_near (times_range strength factor).1 (Int.le_trans (times_range strength factor).2 (by omega)) shifts.1 (by omega) (.inr shifts.2)
  have positive : 0 < p := by have := f.some; grind
  have lsome : 0 < l := by have := f.large; grind
  have ssome : (1 : Rat) ≤ step := by exact_mod_cast f.least
  generalize times strength factor = q at *
  have back : (shift : Rat) / 32768 = 1 / p := by have := f.shift; grind
  rw [show (q : Rat) * shift / 32768 = q * (shift / 32768) by grind, back] at second
  -- All of it times step / p
  have scaled : size (q * (1 / p) * step - strength / l) ≤ step / p := by
    have e : (q : Rat) * (1 / p) * step - strength / l = (q - p * strength / (l * step)) * (step / p) := by grind
    have unit : 0 ≤ (step : Rat) / p := by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (inverse_positive positive)
    rw [size_le] at near
    have a := Rat.mul_le_mul_of_nonneg_right near.1 unit
    have b := Rat.mul_le_mul_of_nonneg_right near.2 unit
    rw [e, size_le]
    grind
  have whole : size (q : Rat) = (q.natAbs : Nat) := by
    unfold size
    have positive : (0 : Rat) ≤ (q.natAbs : Nat) := Rat.natCast_nonneg
    rcases Int.natAbs_eq q with h | h
    · have h : (q : Rat) = (q.natAbs : Nat) := (congrArg (fun x : Int => (x : Rat)) h).trans (Rat.intCast_natCast _)
      grind
    · have h : (q : Rat) = -(q.natAbs : Nat) := (congrArg (fun x : Int => (x : Rat)) h).trans (by rw [Rat.intCast_neg, Rat.intCast_natCast])
      grind
  have sized : size (q * (1 / p) * step) * p = size q * step := by
    have e : (q : Rat) * (1 / p) * step * p = q * step := by grind
    rcases (Rat.le_total : (0 : Rat) ≤ q ∨ (q : Rat) ≤ 0) with h | h
    · have : 0 ≤ (q : Rat) * (1 / p) * step := by
        rw [show (q : Rat) * (1 / p) * step = q * step * p⁻¹ by grind]
        exact Rat.mul_nonneg (Rat.mul_nonneg h (by grind)) (inverse_positive positive)
      rw [show size (q * (1 / p) * step) = q * (1 / p) * step by unfold size; grind, show size (q : Rat) = q by unfold size; grind]
      exact e
    · have : 0 ≤ -((q : Rat) * (1 / p) * step) := by
        rw [show -((q : Rat) * (1 / p) * step) = -q * step * p⁻¹ by grind]
        exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (inverse_positive positive)
      rw [show size (q * (1 / p) * step) = -(q * (1 / p) * step) by unfold size; grind, show size (q : Rat) = -q by unfold size; grind]
      grind
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have a := Rat.mul_nonneg (show 0 ≤ 1 / 2 - ((times q shift : Int) - (q : Rat) * (1 / p)) by unfold size at second; grind) (show (0 : Rat) ≤ step by grind)
    have b := Rat.mul_nonneg (show 0 ≤ 1 / 2 + ((times q shift : Int) - (q : Rat) * (1 / p)) by unfold size at second; grind) (show (0 : Rat) ≤ step by grind)
    rw [size_le] at scaled ⊢
    grind
  · have less : size (q : Rat) ≤ up * p := by
      rw [whole]
      have : ((q.natAbs : Int) : Rat) ≤ ((up * p).floor : Int) := cast_le h
      rw [Rat.intCast_natCast] at this
      exact Rat.le_trans this (floor_near _).1
    have less : size (q * (1 / p) * step) * p ≤ up * step * p := by
      rw [sized]
      have := Rat.mul_le_mul_of_nonneg_right less (show (0 : Rat) ≤ step by grind)
      grind
    have less := Rat.le_of_mul_le_mul_right less positive
    unfold size at *
    grind
  · have most : up * p ≤ size (q : Rat) := by
      rw [whole]
      have next : (up * p).floor + 1 ≤ (q.natAbs : Int) := by omega
      have next := cast_le next
      rw [Rat.intCast_natCast, Rat.intCast_add] at next
      exact Rat.le_trans (Rat.le_of_lt (floor_near (up * p)).2) next
    have most : 1 / 2 * step * p ≤ size (q * (1 / p) * step) * p := by
      rw [sized]
      have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right half (Rat.le_of_lt positive)) most) (show (0 : Rat) ≤ step by grind)
      grind
    have most := Rat.le_of_mul_le_mul_right most positive
    unfold size at *
    grind

/- ---- The tables of all qualities ---- -/

theorem larger_near : ∀ k ∈ List.range 64, 18 ≤ larger k ∧ larger k ≤ 37 ∧ precise k + 2.0002 / larger k ≤ 3 / 10 ∧
    across[k % 8]! * down[k / 8]! ≤ larger k ∧ 0 ≤ across[k % 8]! * down[k / 8]! := by decide +kernel

theorem steps_near (quality : Nat) (color : Bool) {k : Nat} (h : k < 64) : 1 ≤ (jpegSteps quality color)[k]! ∧ (jpegSteps quality color)[k]! ≤ 255 := by
  rw [stepAt_eq quality color k h]
  unfold stepAt
  dsimp only
  repeat' split
  all_goals omega

theorem log2_near {x : Rat} (h : 1 ≤ x) : (2 : Rat) ^ x.floor.toNat.log2 ≤ x ∧ x < 2 * 2 ^ x.floor.toNat.log2 := by
  have near := floor_near x
  have some : 1 ≤ x.floor := Rat.le_floor_iff.mpr (by exact_mod_cast h)
  generalize x.floor = n at *
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  have nonzero : n ≠ 0 := by omega
  have low := Nat.log2_self_le nonzero
  have high := Nat.lt_log2_self (n := n)
  rw [Int.toNat_natCast]
  have low : ((2 ^ n.log2 : Nat) : Rat) ≤ (n : Nat) := by exact_mod_cast low
  have high : ((n : Nat) : Rat) + 1 ≤ ((2 ^ (n.log2 + 1) : Nat) : Rat) := by exact_mod_cast high
  rw [Nat.pow_succ] at high
  have cast : ((n : Int) : Rat) = (n : Nat) := rfl
  rw [cast] at near
  rw [cast_power] at low
  rw [Rat.natCast_mul, cast_power, show ((2 : Nat) : Rat) = 2 from rfl] at high
  grind

theorem fits_of {l : Rat} {step : Nat} (large : 18 ≤ l) (small : l ≤ 37) (some : 1 ≤ step) (most : step ≤ 255) :
    Fits l step (2 ^ more step l) (32768 * 2 ^ more step l / (l * step) + 1 / 2).floor (2 ^ (15 - more step l)) := by
  have some' : (1 : Rat) ≤ step := by exact_mod_cast some
  have most' : (step : Rat) ≤ 255 := by exact_mod_cast most
  have a := Rat.mul_nonneg (show 0 ≤ l - 18 by grind) (show 0 ≤ (step : Rat) by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 37 - l by grind) (show 0 ≤ (step : Rat) by grind)
  have near := log2_near (x := 32767.5 / 32768 * (l * step)) (by grind)
  have few : (32767.5 / 32768 * (l * step)).floor.toNat.log2 ≤ 14 := by
    apply Nat.le_of_lt_succ
    apply (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp
    have : ((2 ^ (32767.5 / 32768 * (l * step)).floor.toNat.log2 : Nat) : Rat) < ((2 ^ 15 : Nat) : Rat) := by
      rw [cast_power]
      have := near.1
      grind
    exact_mod_cast this
  have same : more step l = (32767.5 / 32768 * (l * step)).floor.toNat.log2 := by unfold more; omega
  rw [same]
  have near' := near
  generalize hm : (32767.5 / 32768 * (l * step)).floor.toNat.log2 = m at *
  have p2 : (2 : Rat) ≤ 2 ^ m := by grind
  refine ⟨large, some, p2, by grind, by grind, ?_, ?_, ?_⟩
  · have positive : 0 < l * step := by grind
    have back : 32768 * (2 : Rat) ^ m / (l * step) * (l * step) = 32768 * 2 ^ m := by grind
    have low : 0 ≤ 32768 * (2 : Rat) ^ m / (l * step) := Rat.le_of_mul_le_mul_right (by grind) positive
    have high : 32768 * (2 : Rat) ^ m / (l * step) ≤ 65535 / 2 := by rw [div_le positive]; grind
    refine ⟨Rat.le_floor_iff.mpr (by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind), ?_⟩
    have := (floor_near (32768 * (2 : Rat) ^ m / (l * step) + 1 / 2)).1
    have : (((32768 * (2 : Rat) ^ m / (l * step) + 1 / 2).floor : Int) : Rat) ≤ ((32768 : Int) : Rat) := by rw [show ((32768 : Int) : Rat) = 32768 from rfl]; grind
    exact Rat.intCast_le_intCast.mp this
  · have := floor_near (32768 * 2 ^ m / (l * step) + 1 / 2)
    unfold size
    grind
  · rw [cast_power_int, ← cast_power, ← cast_power, ← Rat.natCast_mul, ← Nat.pow_add, show 15 - m + m = 15 by omega]
    rfl

/-- Weak levels have the larger limit, so one that is above it is above the other one, too. -/
theorem none_below_weak (quality : Nat) (color : Bool) (k : Nat) : (divisionOf quality color).none k ≤ (divisionOf quality color).weak k := by
  refine floor_more (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (power_positive _)))
  simp only [limit]
  split
  · exact Rat.le_refl
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    grind

/- ---- All waves ---- -/

theorem order_places : ∀ i ∈ List.range 64, places[i]! < 64 ∧ (places[i]! = 0 ↔ i = 0) := by decide +kernel
/-- The place in the file of each wave -/
def position (k : Nat) : Nat := places.idxOf k
theorem position_right : ∀ k ∈ List.range 64, position k < 64 ∧ places[position k]! = k := by decide +kernel
theorem position_places : ∀ i ∈ List.range 64, position places[i]! = i := by decide +kernel

/-- The level of a wave that the file has -/
def Division.kept (d : Division) (strength : Nat → Int) (k : Nat) : Int := if k = 0 ∨ d.stays strength (position k) then d.level strength k else 0

/-- Left out only because no other one is near -/
def Division.alone (d : Division) (strength : Nat → Int) (k : Nat) : Bool := d.some strength k && !d.stays strength (position k)

theorem unit_wide {quality : Nat} {color : Bool} {k : Nat} (h : k < 64) :
    1 / (2 * 2 ^ more (jpegSteps quality color)[k]! (larger k)) ≤ unit k (jpegSteps quality color)[k]! := by
  obtain ⟨large, small, _, low, positive⟩ := larger_near k (List.mem_range.mpr h)
  obtain ⟨some, most⟩ := steps_near quality color h
  have fits := fits_of large small some most
  generalize (jpegSteps quality color)[k]! = step at *
  have some' : (1 : Rat) ≤ step := by exact_mod_cast some
  unfold unit
  have less : bits k step ≤ more step (larger k) := by
    unfold bits more
    refine Nat.le_min.mpr ⟨Nat.min_le_left .., Nat.le_trans (Nat.min_le_right ..) ?_⟩
    have mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
      by_cases zero : a = 0
      · subst zero; simp
      · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le zero) h)
    refine mono (Int.toNat_le_toNat (floor_more ?_))
    have := Rat.mul_nonneg (show 0 ≤ larger k - across[k % 8]! * down[k / 8]! by grind) (show 0 ≤ (step : Rat) by grind)
    have := Rat.mul_nonneg positive (show 0 ≤ (step : Rat) by grind)
    grind
  have powers : (2 : Rat) ^ bits k step ≤ 2 ^ more step (larger k) := by
    have : (2 : Nat) ^ bits k step ≤ 2 ^ more step (larger k) := Nat.pow_le_pow_right (by omega) less
    have : ((2 ^ bits k step : Nat) : Rat) ≤ ((2 ^ more step (larger k) : Nat) : Rat) := by exact_mod_cast this
    simpa only [cast_power] using this
  have one : 0 < (2 : Rat) ^ bits k step := power_positive _
  have := fits.some
  rw [div_le (by grind)]
  have : 1 / 2 / 2 ^ bits k step * (2 : Rat) ^ bits k step = 1 / 2 := by grind
  have := Rat.mul_nonneg (show 0 ≤ 1 / 2 / (2 : Rat) ^ bits k step by
    rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (inverse_positive one)) (show 0 ≤ (2 : Rat) ^ more step (larger k) - 2 ^ bits k step by grind)
  grind

/-- **The levels of the file keep all limits**, for each quality and every strength of 16 bits, if the strengths are precise. -/
theorem written_keeps {quality : Nat} {color : Bool} {sample : Nat → Rat} {strength : Nat → Int}
    (range : ∀ k, k < 64 → -32768 ≤ strength k ∧ strength k ≤ 32767)
    (near : ∀ k, k < 64 → size (strength k - larger k * waveOf sample k) ≤ larger k * precise k) :
    Keeps quality color sample (fun k => (divisionOf quality color).kept strength k * (jpegSteps quality color)[k]!) ((divisionOf quality color).alone strength) := by
  let d := divisionOf quality color
  -- Everything about one wave
  have all (k) (h : k < 64) (alone : Bool) : let step := (jpegSteps quality color)[k]!
      let up := limit step (own k) (most (leftOut quality color) step (standardSteps quality color)[k]!) 0 alone
      size ((d.level strength k : Int) * step - waveOf sample k) ≤ step / 2 + 3 / 10 ∧
      (((d.quotient strength k).natAbs : Int) ≤ (if alone then d.weak k else d.none k) →
        size (waveOf sample k) ≤ limit step (own k) (most (leftOut quality color) step (standardSteps quality color)[k]!) (unit k step) alone * step + 3 / 10) ∧
      ((if alone then d.weak k else d.none k) < ((d.quotient strength k).natAbs : Int) → step / 2 - 3 / 10 ≤ size (waveOf sample k)) := by
    intro step up
    obtain ⟨large, small, room, _, _⟩ := larger_near k (List.mem_range.mpr h)
    obtain ⟨some, most'⟩ := steps_near quality color h
    have fits := fits_of large small some most'
    have half : 1 / 2 ≤ up := by
      show 1 / 2 ≤ limit _ _ _ _ _
      have : (0 : Rat) ≤ ((k % 8 + k / 8 : Nat) : Rat) := Rat.natCast_nonneg
      unfold limit own JpegLimits.most
      generalize (((20 * (standardSteps quality color)[k]!).floor : Rat) / 40 + leftOut quality color) / (step : Rat) = may
      cases alone <;> split <;> grind
    have right := wave_right fits (strength := strength k) (up := up) (range k h) half
    have exact : size (strength k / larger k - waveOf sample k) ≤ precise k := by
      have h := near k h
      have lsome : 0 < larger k := by grind
      rw [size_le] at h ⊢
      have back : (strength k : Rat) / larger k * larger k = strength k := by grind
      constructor <;> refine Rat.le_of_mul_le_mul_right ?_ lsome <;> grind
    have wide := unit_wide (quality := quality) (color := color) h
    have bound : (if alone then d.weak k else d.none k) = (up * 2 ^ more step (larger k)).floor := by cases alone <;> rfl
    have quotient : d.quotient strength k = times (strength k) (32768 * 2 ^ more step (larger k) / (larger k * step) + 1 / 2).floor := rfl
    have level : d.level strength k = times (d.quotient strength k) (2 ^ (15 - more step (larger k))) := rfl
    rw [bound, level, quotient]
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · have := right.1
      rw [size_le] at *
      grind
    · have := right.2.1 h
      have plus : limit step (own k) (JpegLimits.most (leftOut quality color) step (standardSteps quality color)[k]!) (unit k step) alone = up + unit k step := by
        show limit _ _ _ _ _ = limit _ _ _ _ _ + _
        unfold limit; grind
      have : 0 ≤ unit k step := by
        have := fits.some
        refine Rat.le_trans ?_ wide
        rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (inverse_positive (by grind))
      have := Rat.mul_nonneg this (show (0 : Rat) ≤ step from Rat.natCast_nonneg)
      rw [plus]
      unfold size at *
      grind
    · have := right.2.2 h
      unfold size at *
      grind
  refine ⟨?_, fun k some h => ?_, fun i j first less near inside => ?_⟩
  · have := (all 0 (by omega) false).1
    simpa [Division.kept] using this
  · dsimp only
    have usual := all k h false
    have alone := all k h true
    dsimp only at usual alone
    simp only [Bool.false_eq_true, ite_true, ite_false] at usual alone
    have place := position_right k (List.mem_range.mpr h)
    by_cases stays : d.stays strength (position k)
    · right
      have kept : d.kept strength k = d.level strength k := by unfold Division.kept; rw [ite_eq_left (.inr stays)]
      have larger : d.some strength k := by
        unfold Division.stays at stays
        rw [place.2] at stays
        simp only [Bool.and_eq_true] at stays
        exact stays.1
      simp only [Division.some, Bool.and_eq_true, decide_eq_true_eq] at larger
      show size ((d.kept strength k : Int) * _ - _) ≤ _ ∧ _
      rw [kept]
      exact ⟨usual.1, usual.2.2 larger.2⟩
    · left
      have kept : d.kept strength k = 0 := by unfold Division.kept; rw [ite_eq_right (by simp [stays]; omega)]
      refine ⟨?_, ?_⟩
      · show ((d.kept strength k : Int) : Rat) * _ = 0
        rw [kept]; simp
      · by_cases larger : d.some strength k
        · have is : (divisionOf quality color).alone strength k = true := by
            show d.alone strength k = true
            simp [Division.alone, larger, stays]
          rw [is]
          refine alone.2.1 ?_
          unfold Division.stays at stays
          rw [place.2] at stays
          simp only [larger, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at stays
          have := stays.1.1.1.1
          omega
        · have is : (divisionOf quality color).alone strength k = false := by
            show d.alone strength k = false
            simp [Division.alone, larger]
          rw [is]
          refine usual.2.1 ?_
          simp only [Division.some, Bool.and_eq_true, decide_eq_true_eq, not_and] at larger
          have := larger (by omega)
          omega
  · rintro ⟨a, b⟩
    have a : d.alone strength places[i]! = true := a
    have b : d.alone strength places[j]! = true := b
    unfold Division.alone at a b
    rw [position_places i (List.mem_range.mpr (by omega))] at a
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at a b
    have a2 := a.2
    unfold Division.stays at a2
    have : j = i + 1 ∨ j = i + 2 := by omega
    rcases this with rfl | rfl
    · rw [a.1, b.1, decide_eq_true (show i < 63 by omega)] at a2
      simp only [Bool.true_and, Bool.or_true, Bool.true_or] at a2
      exact absurd a2 (by simp)
    · rw [a.1, b.1, decide_eq_true (show i < 62 by omega)] at a2
      simp only [Bool.true_and, Bool.or_true] at a2
      exact absurd a2 (by simp)

end Kotsubu.Spec.JpegWritten
