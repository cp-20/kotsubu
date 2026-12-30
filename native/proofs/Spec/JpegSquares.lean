import Spec.JpegLimitsFit
import Spec.JpegPushed
import Spec.Patterns

/-! # A square of a JPEG file loses little: from its levels to its 64 values

JpegLimits.lean adds up what the waves of the worst square lose, and JpegPushed.lean what the writer counts for a
square with samples behind white and black. Both are about lists of waves. Here are the pictures: 64 values that
the source has, 64 samples of the writer, the levels of the file, and 64 values that a decoder shows.

- `square_loses_little` and `square_mean`: the levels keep the limits of the writer.
- `pushed_loses_little` and `pushed_mean`: the writer has looked at the square.

For both, the sum of the squares of what is lost beyond half steps of the standard is at most 64 · (1.75 allowances)², and
the mean is at most an allowance off. This is about whole squares. Those that the edge of the picture cuts have less room, and nothing is proven about them. -/

namespace Kotsubu.Spec.JpegSquares

open JpegPushed

/-- Wave k at place i of a square (T.81, A.3.3) -/
def pattern (k i : Nat) : Rat := cosines[k]![i]!

/-- The sum of its squares. It isn't exactly 1, because our cosines have 64 bits. -/
def squares (k : Nat) : Rat := along 64 (pattern k) (pattern k)

/-- How strong a wave is in 64 values -/
def waveOf (values : Nat → Rat) (k : Nat) : Rat := along 64 values (pattern k) / squares k

/-- The values for which these strengths stand -/
def valuesOf (strengths : Nat → Rat) (i : Nat) : Rat := total ((List.range 64).map fun k => strengths k * pattern k i)

theorem basis : Basis 64 (List.range 64) pattern := cosines_basis

/- ---- Waves and values ---- -/

def row (u : Nat) : Rat := total ((List.range 8).map fun i => wave u (2 * i + 1) * wave u (2 * i + 1))

theorem row_near : ∀ u ∈ List.range 8, 9999 / 10000 ≤ row u ∧ row u ≤ 10001 / 10000 := by unfold row; decide +kernel

theorem pattern_eq {k i : Nat} (hk : k < 64) (hi : i < 64) :
    pattern k i = wave (k % 8) (2 * (i % 8) + 1) * wave (k / 8) (2 * (i / 8) + 1) := by
  simp [pattern, cosines, hk, hi, Nat.mod_lt, show k / 8 < 8 by omega, show i / 8 < 8 by omega]

theorem squares_rows {k : Nat} (hk : k < 64) : squares k = row (k % 8) * row (k / 8) := by
  have := total_products 8 (fun i => wave (k % 8) (2 * i + 1) * wave (k % 8) (2 * i + 1))
    (fun i => wave (k / 8) (2 * i + 1) * wave (k / 8) (2 * i + 1))
  unfold row
  rw [← this]
  refine congrArg total (List.map_congr_left fun i hi => ?_)
  rw [pattern_eq hk (List.mem_range.mp hi)]
  grind

theorem squares_near {k : Nat} (hk : k < 64) : 999 / 1000 ≤ squares k := by
  have both := squares_rows hk
  have a := (row_near (k % 8) (List.mem_range.mpr (by omega))).1
  have b := (row_near (k / 8) (List.mem_range.mpr (by omega))).1
  have := Rat.mul_nonneg (show 0 ≤ row (k % 8) - 9999 / 10000 by grind) (show 0 ≤ row (k / 8) - 9999 / 10000 by grind)
  rw [both]
  grind

theorem along_minus (n : Nat) (f g k : Nat → Rat) : along n (fun i => f i - g i) k = along n f k - along n g k := by
  have := along_add n f (fun i => -1 * g i) k
  rw [along_mul] at this
  rw [show (fun i => f i - g i) = fun i => f i + -1 * g i from funext fun i => by grind, this]
  grind

theorem waveOf_minus (f g : Nat → Rat) (k : Nat) : waveOf (fun i => f i - g i) k = waveOf f k - waveOf g k := by
  unfold waveOf
  rw [along_minus]
  grind

theorem waveOf_times (c : Rat) (f : Nat → Rat) (k : Nat) : waveOf (fun i => c * f i) k = c * waveOf f k := by
  unfold waveOf
  rw [along_mul]
  grind

/-- The waves of these values are the strengths that they were made from. -/
theorem waveOf_values (strengths : Nat → Rat) {k : Nat} (hk : k < 64) : waveOf (valuesOf strengths) k = strengths k := by
  have inside := List.mem_range.mpr hk
  have some : squares k ≠ 0 := basis.some k inside
  have only := only_itself 64 (List.range 64) pattern strengths basis.angles k inside
  have sum : along 64 (valuesOf strengths) (pattern k) = strengths k * squares k := by
    show along 64 (fun i => total ((List.range 64).map fun s => strengths s * pattern s i)) (pattern k) = _
    rw [along_total 64 (List.range 64) (fun s i => strengths s * pattern s i) (pattern k)]
    rw [show ((List.range 64).map fun s => along 64 (fun i => strengths s * pattern s i) (pattern k)) =
      (List.range 64).map fun s => strengths s * along 64 (pattern s) (pattern k) from List.map_congr_left fun s _ => along_mul ..]
    exact only
  unfold waveOf
  rw [sum]
  grind

/-- If each of 64 values is small, their waves are, too: Parseval's theorem -/
theorem waves_within {values : Nat → Rat} {most more : Rat} (each : ∀ i, i < 64 → distance (values i) 0 ≤ most)
    (room : most ^ 2 ≤ 999 / 1000 * more ^ 2) : Within (List.range 64) (waveOf values) more := by
  have all : along 64 values values ≤ 64 * most ^ 2 := by
    have := total_le (List.range 64) (fun i => values i * values i) (fun _ => most ^ 2) fun i hi => by
      have near := distance_le.mp (each i (List.mem_range.mp hi))
      have := Rat.mul_nonneg (show 0 ≤ most - values i by grind) (show 0 ≤ most + values i by grind)
      grind
    rw [total_same] at this
    exact this
  rw [parseval basis.complete basis.some values] at all
  have less := total_le (List.range 64) (fun k => 999 / 1000 * waveOf values k ^ 2)
    (fun k => (along 64 values (pattern k) / along 64 (pattern k) (pattern k)) ^ 2 * along 64 (pattern k) (pattern k)) fun k hk => by
      have := Rat.mul_nonneg (square_positive (waveOf values k)) (show 0 ≤ squares k - 999 / 1000 by
        have := squares_near (List.mem_range.mp hk); grind)
      show _ ≤ waveOf values k ^ 2 * squares k
      grind
  rw [total_mul] at less
  unfold Within
  rw [List.length_range]
  have : ((64 : Nat) : Rat) = 64 := rfl
  rw [this]
  grind

/- ---- The mean ---- -/

/-- The first wave is the same everywhere, about 1 / 8. -/
def flat : Rat := wave 0 1 * wave 0 1

theorem flat_near : 0 < flat ∧ flat ≤ 125001 / 1000000 := by decide +kernel

theorem pattern_flat {i : Nat} (hi : i < 64) : pattern 0 i = flat := by
  rw [pattern_eq (by omega) hi]
  simp [flat, wave]

/-- The sum of 64 values is about 8 times the first wave. -/
theorem total_values (values : Nat → Rat) : total ((List.range 64).map values) = 64 * flat * waveOf values 0 := by
  have sum : along 64 values (pattern 0) = flat * total ((List.range 64).map values) := by
    rw [← total_mul]
    exact congrArg total (List.map_congr_left fun i hi => by rw [pattern_flat (List.mem_range.mp hi), Rat.mul_comm])
  have own : squares 0 = 64 * (flat * flat) := by
    show _ = ((64 : Nat) : Rat) * _
    rw [← total_same]
    exact congrArg total (List.map_congr_left fun i hi => by rw [pattern_flat (List.mem_range.mp hi)])
  have positive := flat_near.1
  unfold waveOf
  rw [sum, own]
  generalize total ((List.range 64).map values) = all
  generalize flat = f at *
  have some : 64 * (f * f) ≠ 0 := by
    have := Rat.mul_pos positive positive
    grind
  have back : f * all / (64 * (f * f)) * (64 * (f * f)) = f * all := Rat.div_mul_cancel some
  generalize f * all / (64 * (f * f)) = first at *
  have zero : f * (all - 64 * f * first) = 0 := by grind
  rcases Rat.mul_eq_zero.mp zero with h | h
  · grind
  · grind

theorem total_small {values : Nat → Rat} {most : Rat} (each : ∀ i, i < 64 → distance (values i) 0 ≤ most) :
    distance (total ((List.range 64).map values)) 0 ≤ 64 * most := by
  have above := total_le (List.range 64) values (fun _ => most) fun i hi => by
    have := distance_le.mp (each i (List.mem_range.mp hi)); grind
  have below := total_le (List.range 64) (fun _ => -most) values fun i hi => by
    have := distance_le.mp (each i (List.mem_range.mp hi)); grind
  rw [total_same, show ((64 : Nat) : Rat) = 64 from rfl] at above below
  rw [distance_le]
  grind

/- ---- Both rules for one square ---- -/

/-- What a whole square has: the exact values of the source, the samples of the writer (jpeg_samples and jpeg_halves in
    formulas.mjs: at most 0.514 off), what the file stands for, and what a decoder makes of it, which only rounds. Values that
    are cut off at white and black stand for themselves. -/
structure Square where
  source : Nat → Rat
  sample : Nat → Rat
  file : Nat → Rat
  shown : Nat → Rat
  samples : ∀ i, i < 64 → distance (source i) (sample i) ≤ 518 / 1000
  rounded : ∀ i, i < 64 → distance (shown i) (file i) ≤ 1 / 2

/-- What a wave of the picture loses beyond half a step -/
def Square.loses (s : Square) (half : Nat → Rat) (k : Nat) : Rat :=
  beyond (half k) (waveOf s.source k) (waveOf s.shown k - waveOf s.source k)

theorem Square.samples_within (s : Square) : Within (List.range 64) (fun k => waveOf s.source k - waveOf s.sample k) (519 / 1000) := by
  have := waves_within (values := fun i => s.source i - s.sample i) (most := 518 / 1000) (more := 519 / 1000)
    (fun i hi => by have := distance_le.mp (s.samples i hi); rw [distance_le]; grind) (by grind)
  rwa [show waveOf (fun i => s.source i - s.sample i) = _ from funext fun k => waveOf_minus ..] at this

theorem Square.rounded_within (s : Square) : Within (List.range 64) (fun k => waveOf s.shown k - waveOf s.file k) (501 / 1000) := by
  have := waves_within (values := fun i => s.shown i - s.file i) (most := 1 / 2) (more := 501 / 1000)
    (fun i hi => by have := distance_le.mp (s.rounded i hi); rw [distance_le]; grind) (by grind)
  rwa [show waveOf (fun i => s.shown i - s.file i) = _ from funext fun k => waveOf_minus ..] at this

/-- By how much the sum of all 64 values changes -/
def Square.changes (s : Square) : Rat := total ((List.range 64).map fun i => s.shown i - s.source i)

theorem Square.changes_little (s : Square) {off limit : Rat} (mean : size (waveOf s.file 0 - waveOf s.sample 0) ≤ off)
    (fits : 125001 / 1000000 * off + 1018 / 1000 ≤ limit) : distance s.changes 0 ≤ 64 * limit := by
  have shown := total_small (values := fun i => s.shown i - s.file i) (most := 1 / 2) fun i hi => by
    have := distance_le.mp (s.rounded i hi); rw [distance_le]; grind
  have source := total_small (values := fun i => s.sample i - s.source i) (most := 518 / 1000) fun i hi => by
    have := distance_le.mp (s.samples i hi); rw [distance_le]; grind
  have file := total_values fun i => s.file i - s.sample i
  rw [waveOf_minus] at file
  have parts : s.changes = total ((List.range 64).map fun i => s.shown i - s.file i) +
      (total ((List.range 64).map fun i => s.file i - s.sample i) + total ((List.range 64).map fun i => s.sample i - s.source i)) := by
    unfold Square.changes
    rw [← total_add, ← total_add]
    exact congrArg total (List.map_congr_left fun i _ => by grind)
  have above := Rat.mul_nonneg (show 0 ≤ off - (waveOf s.file 0 - waveOf s.sample 0) by unfold size at mean; grind) (Rat.le_of_lt flat_near.1)
  have below := Rat.mul_nonneg (show 0 ≤ off + (waveOf s.file 0 - waveOf s.sample 0) by unfold size at mean; grind) (Rat.le_of_lt flat_near.1)
  have more := Rat.mul_nonneg (show 0 ≤ off by unfold size at mean; grind) (show 0 ≤ 125001 / 1000000 - flat by have := flat_near.2; grind)
  rw [parts, file]
  rw [distance_le] at *
  grind

/- ---- A square whose levels keep the limits ---- -/

section
open JpegLimits

/-- What `lost` in JpegLimits.lean has to do with the levels: a wave is left out below its limit, or its level is the nearest one. -/
theorem lost_covers {step : Nat} {own most unit half strength level : Rat} {alone : Bool}
    (kept : level = 0 ∧ size strength ≤ limit step own most unit alone * step + 3 / 10 ∨
      size (level - strength) ≤ step / 2 + 3 / 10 ∧ step / 2 - 3 / 10 ≤ size strength) :
    beyond half strength (level - strength) ≤ lost step own most unit half alone := by
  unfold beyond lost
  generalize limit step own most unit alone * step = up at *
  generalize (step : Rat) / 2 = part at *
  rcases kept with ⟨rfl, small⟩ | ⟨near, large⟩
  · have : size (0 - strength) = size strength := by unfold size; grind
    rw [this]
    grind
  · grind

/-- Of three levels in a row, at most one is left out because it stands alone. -/
def Spaced (alone : Nat → Bool) : List Nat → Prop
  | a :: b :: c :: rest => ¬(alone a ∧ alone b) ∧ ¬(alone a ∧ alone c) ∧ ¬(alone b ∧ alone c) ∧ Spaced alone rest
  | _ => True

theorem spaced_of {alone : Nat → Bool} (list : List Nat)
    (h : ∀ i j, i < j → j ≤ i + 2 → j < list.length → ¬(alone list[i]! ∧ alone list[j]!)) : Spaced alone list := by
  fun_induction Spaced alone list with
  | case1 a b c rest ih =>
    refine ⟨?_, ?_, ?_, ih fun i j less near inside => ?_⟩
    · simpa using h 0 1 (by omega) (by omega) (by simp)
    · simpa using h 0 2 (by omega) (by omega) (by simp)
    · simpa using h 1 2 (by omega) (by omega) (by simp)
    · simpa using h (i + 3) (j + 3) (by omega) (by omega) (by simpa using inside)
  | case2 => trivial

/-- A level that stands alone can be left out up to a larger limit, never up to a smaller one. -/
theorem alone_more (extra : Rat) (w : Wave) : w.squared extra false ≤ w.squared extra true := by
  have wider : limit w.step (own w.place) (most extra w.step w.standard) (unit w.place w.step) false ≤
      limit w.step (own w.place) (most extra w.step w.standard) (unit w.place w.step) true := by
    unfold limit
    generalize own w.place = own
    generalize most extra w.step w.standard = most
    split
    · grind
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      grind
  have scaled := Rat.mul_le_mul_of_nonneg_right wider (show (0 : Rat) ≤ w.step from Rat.natCast_nonneg)
  refine squared_le ?_ ?_ <;> unfold lost <;> grind

theorem sum_covers {extra : Rat} {alone : Nat → Bool} (wave : Nat → Wave) : ∀ (list : List Nat) (all : Rat), list.length % 3 = 0 → Spaced alone list →
    all + total (list.map fun k => (wave k).squared extra (alone k)) ≤ sum extra all (list.map wave)
  | [], all, _, _ => by simp [sum, total_nil, Rat.add_zero]
  | [_], _, h, _ => by simp at h
  | [_, _], _, h, _ => by simp at h
  | a :: b :: c :: rest, all, h, spaced => by
    obtain ⟨ab, ac, bc, later⟩ := spaced
    have ih := sum_covers (extra := extra) wave rest (all + three extra (wave a) (wave b) (wave c)) (by simp only [List.length_cons] at h; omega) later
    simp only [List.map_cons, total_cons, sum]
    refine Rat.le_trans ?_ ih
    have more_a := alone_more extra (wave a)
    have more_b := alone_more extra (wave b)
    have more_c := alone_more extra (wave c)
    unfold three
    generalize alone a = x at *
    generalize alone b = y at *
    generalize alone c = z at *
    cases x <;> cases y <;> cases z <;>
      first | exact absurd ⟨rfl, rfl⟩ ab | exact absurd ⟨rfl, rfl⟩ ac | exact absurd ⟨rfl, rfl⟩ bc | grind

theorem places_perm : places.Perm (List.range 64) := by decide +kernel

/-- The limits that the writer keeps for the levels of a square. `alone` are those that are left out because no other level is near. -/
structure Keeps (quality : Nat) (color : Bool) (sample : Nat → Rat) (level : Nat → Rat) (alone : Nat → Bool) : Prop where
  mean : size (level 0 - waveOf sample 0) ≤ (jpegSteps quality color)[0]! / 2 + 3 / 10
  others : ∀ k, 0 < k → k < 64 →
    let step := (jpegSteps quality color)[k]!
    level k = 0 ∧ size (waveOf sample k) ≤
      limit step (own k) (most (leftOut quality color) step (standardSteps quality color)[k]!) (unit k step) (alone k) * step + 3 / 10 ∨
    size (level k - waveOf sample k) ≤ step / 2 + 3 / 10 ∧ step / 2 - 3 / 10 ≤ size (waveOf sample k)
  spaced : ∀ i j, 0 < i → i < j → j ≤ i + 2 → j < 64 → ¬(alone places[i]! ∧ alone places[j]!)

/-- Half a step of the standard. The mean has nothing. -/
def halfStep (quality : Nat) (color : Bool) (k : Nat) : Rat := if k = 0 then 0 else (standardSteps quality color)[k]! / 2

theorem keeps_within {quality : Nat} {color : Bool} {sample level : Nat → Rat} {alone : Nat → Bool} (from1 : 1 ≤ quality) (to100 : quality ≤ 100)
    (keeps : Keeps quality color sample level alone) :
    Within (List.range 64) (fun k => beyond (halfStep quality color k) (waveOf sample k) (level k - waveOf sample k)) (left quality) := by
  have fits := (all_fit quality from1 to100 color).1
  simp only [JpegLimits.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  let wave (k : Nat) : Wave := { place := k, step := (jpegSteps quality color)[k]!, standard := (standardSteps quality color)[k]! }
  let found (k : Nat) : Rat := beyond (halfStep quality color k) (waveOf sample k) (level k - waveOf sample k) ^ 2
  have order : places = 0 :: places.tail := rfl
  have tail_places (k) (hk : k ∈ places.tail) : 0 < k ∧ k < 64 := (by decide +kernel : ∀ k ∈ places.tail, 0 < k ∧ k < 64) k hk
  have spaced : Spaced alone places.tail := spaced_of _ fun i j less near inside => by
    have length : places.tail.length = 63 := rfl
    have at_tail (n) : places.tail[n]! = places[n + 1]! := by
      conv => rhs; rw [order]
      simp
    rw [at_tail, at_tail]
    exact keeps.spaced (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)
  have worst_le : (((jpegSteps quality color)[0]! : Nat) / 2 + 3 / 10 : Rat) ^ 2 +
      total (places.tail.map fun k => (wave k).squared (leftOut quality color) (alone k)) ≤ worst quality color := by
    have h := sum_covers (extra := leftOut quality color) wave places.tail
      ((((jpegSteps quality color)[0]! : Nat) / 2 + 3 / 10 : Rat) ^ 2) (by decide) spaced
    exact h
  have mean : found 0 ≤ (((jpegSteps quality color)[0]! : Nat) / 2 + 3 / 10 : Rat) ^ 2 := by
    refine squared_le (beyond_positive ..) ?_
    have := keeps.mean
    unfold beyond halfStep
    have positive : 0 ≤ size (waveOf sample 0) := by unfold size; grind
    have : 0 ≤ size (level 0 - waveOf sample 0) := by unfold size; grind
    simp only [ite_true]
    grind
  have others := total_le places.tail found (fun k => (wave k).squared (leftOut quality color) (alone k)) fun k hk => by
    obtain ⟨some, inside⟩ := tail_places k hk
    refine squared_le (beyond_positive ..) ?_
    have := lost_covers (half := (standardSteps quality color)[k]! / 2) (keeps.others k some inside)
    rwa [show halfStep quality color k = (standardSteps quality color)[k]! / 2 by unfold halfStep; rw [ite_eq_right (by omega)]]
  have same : total ((List.range 64).map found) = found 0 + total (places.tail.map found) := by
    rw [← total_perm (places_perm.map found)]
    conv => lhs; rw [order]
    rw [List.map_cons, total_cons]
  show total ((List.range 64).map found) ≤ _
  rw [same, List.length_range, show ((64 : Nat) : Rat) = 64 from rfl]
  grind

/-- **No square of a JPEG file loses more than the definition allows**, if its levels keep the limits of the writer -/
theorem square_loses_little {quality : Nat} {color : Bool} {level : Nat → Rat} {alone : Nat → Bool} (s : Square) (from1 : 1 ≤ quality) (to100 : quality ≤ 100)
    (keeps : Keeps quality color s.sample level alone) (stands : s.file = valuesOf level) :
    Within (List.range 64) (s.loses (halfStep quality color)) (7 / 4 * allowance quality) := by
  have positive : 0 < left quality := by have := rest_positive quality; unfold rest at this; grind
  refine loses_little positive s.samples_within s.rounded_within (keeps_within from1 to100 keeps) (fun k hk => ?_)
    (by unfold left; grind)
  rw [stands, waveOf_values level (List.mem_range.mp hk)]
  exact Rat.le_refl

/-- Its mean is at most an allowance off. -/
theorem square_mean {quality : Nat} {color : Bool} {level : Nat → Rat} {alone : Nat → Bool} (s : Square) (from1 : 1 ≤ quality) (to100 : quality ≤ 100)
    (keeps : Keeps quality color s.sample level alone) (stands : s.file = valuesOf level) : distance s.changes 0 ≤ 64 * allowance quality := by
  have fits := (all_fit quality from1 to100 color).2
  simp only [meanFits, decide_eq_true_eq] at fits
  have small : allowance quality ≤ 11 := by unfold allowance; grind
  refine s.changes_little (off := (jpegSteps quality color)[0]! / 2 + 3 / 10) ?_ (by grind)
  rw [stands, waveOf_values level (by omega)]
  exact keeps.mean

end

/-- **Neither does one with samples behind white and black.** The writer has found `lost` for its levels, and `other` for them without
    what is `behind`. What a decoder shows can stand for all values between both. -/
theorem pushed_loses_little {quality : Nat} {half level behind lost other error : Nat → Rat} {t : Rat} (s : Square) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (stands : s.file = fun i => valuesOf level i - t * behind i)
    (check : Within (List.range 64) lost (rest quality)) (check_other : Within (List.range 64) other (rest quality))
    (precise : Within (List.range 64) error (45 / 100))
    (near : ∀ k, k < 64 → beyond (half k) (waveOf s.sample k) (level k - waveOf s.sample k) ≤ lost k + error k)
    (near_other : ∀ k, k < 64 → beyond (half k) (waveOf s.sample k) (level k - waveOf behind k - waveOf s.sample k) ≤ other k + error k) :
    Within (List.range 64) (s.loses half) (7 / 4 * allowance quality) := by
  have found := pushed_within h0 h1 check check_other precise (fun k hk => near k (List.mem_range.mp hk)) fun k hk => near_other k (List.mem_range.mp hk)
  refine loses_little (by have := rest_positive quality; grind) s.samples_within s.rounded_within found (fun k hk => ?_)
    (by unfold rest JpegLimits.left; grind)
  rw [stands, waveOf_minus, waveOf_times, waveOf_values level (List.mem_range.mp hk)]
  exact Rat.le_refl

/-- Its mean is right, too. The writer has `found` how far the first wave is off, for the same values between both. -/
theorem pushed_mean {quality : Nat} {found : Rat} (s : Square) (near : size (waveOf s.file 0 - waveOf s.sample 0 - found) ≤ 3 / 10)
    (check : size found ≤ 8 * (allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8)) : distance s.changes 0 ≤ 64 * allowance quality := by
  have small : allowance quality ≤ 11 := by unfold allowance; grind
  exact s.changes_little (off := 8 * (allowance quality - 52 / 100 - 1 / 2)) (by unfold size at *; grind) (by grind)

end Kotsubu.Spec.JpegSquares
