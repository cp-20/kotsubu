import Spec.JpegVerdict

/-! # Cutting a square that passed the writer's test

Construct one free field from the whole square. If the visible samples
carry at most their share of what is left and the visible sum is small,
the very same decision suffices for the square cut by the picture. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares Loss

/-- Round up to the smaller of a wave and a half step. Reserving one part
    in a million makes the choice free also for the unnormalised pattern. -/
def portion (h a e : Rat) : Rat :=
  let l := min (size a) (0.999999 * h)
  max (-l) (min l e)

theorem portion_free {h t : Rat} (a e : Rat) (pos : 0 ≤ h) (lo : 0 ≤ t) (hi : t ≤ 1.000001) :
    size (t * portion h a e) ≤ min (size (t * a)) h := by
  have paid : size (portion h a e) ≤ size a ∧ size (portion h a e) ≤ 0.999999 * h := by
    unfold portion size
    grind
  have first := Rat.mul_le_mul_of_nonneg_left paid.1 lo
  have other := Rat.mul_le_mul_of_nonneg_left paid.2 lo
  have := Rat.mul_le_mul_of_nonneg_right hi pos
  rw [size_times, size_times, show size t = t by unfold size; grind]
  grind

theorem portion_rest {h : Rat} (a e : Rat) (small : h ≤ 128) :
    size (e - portion h a e) ≤ beyond h a e + 0.000128 := by
  unfold portion beyond size
  grind

def roundingField (quality : Nat) (color : Bool) (v e : Nat → Rat) : Nat → Rat :=
  valuesOf (fun k => portion (halfStep quality color k) (waveOf v k) (waveOf e k))

theorem rounding_free (quality : Nat) (color : Bool) (v e : Nat → Rat) :
    Free quality color v (roundingField quality color v e) := by
  intro k hk
  rw [free_part _ _ _ hk, dot_wave _ hk, dot_wave _ hk, roundingField, waveOf_values _ hk]
  have := squares_near hk
  exact portion_free _ _ (half_limits quality color hk).1 (by grind) (squares_upper hk)

def remaining (quality : Nat) (color : Bool) (s : Square) (i : Nat) : Rat :=
  s.shown i - s.source i - roundingField quality color s.source (fun j => s.shown j - s.source j) i

theorem remaining_within (s : Square) {quality : Nat} {color : Bool}
    (bound : Within (List.range 64) (s.loses (halfStep quality color)) (7 / 4 * allowance quality - 1 / 1000)) :
    Within (List.range 64) (waveOf (remaining quality color s)) (7 / 4 * allowance quality - 0.000872) := by
  have a : 3 / 2 ≤ allowance quality := by unfold allowance; grind
  have extra : Within (List.range 64) (fun _ => 0.000128) 0.000128 := by
    unfold Within
    rw [total_same]
    exact Rat.le_refl
  have both := Within.add (by grind) (by decide +kernel) bound extra
  have paid : Within (List.range 64) (fun k => size (waveOf (remaining quality color s) k))
      (7 / 4 * allowance quality - 0.000872) := by
    refine Within.less (both.more (by grind) (by grind)) fun k hk => ?_
    constructor
    · unfold size
      grind
    · have inside := List.mem_range.mp hk
      unfold remaining roundingField Square.loses
      rw [waveOf_minus, waveOf_values _ inside, waveOf_minus]
      exact portion_rest _ _ (half_limits quality color inside).2
  simpa only [Within, size_squared] using paid

theorem whole_cost (s : Square) {quality : Nat} {color : Bool}
    (bound : Within (List.range 64) (s.loses (halfStep quality color)) (7 / 4 * allowance quality - 1 / 1000)) :
    1.000001 * along 64 (remaining quality color s) (remaining quality color s) ≤
      64 * (7 / 4 * allowance quality) ^ 2 := by
  let r := remaining quality color s
  have cost : along 64 r r ≤ 1.000001 * total ((List.range 64).map fun k => waveOf r k ^ 2) := by
    rw [parseval basis.complete basis.some r, ← total_mul]
    apply total_le
    intro k hk
    change waveOf r k ^ 2 * squares k ≤ _
    have := Rat.mul_le_mul_of_nonneg_right (squares_upper (List.mem_range.mp hk)) (square_positive (waveOf r k))
    grind
  have a : 3 / 2 ≤ allowance quality ∧ allowance quality ≤ 11 := by unfold allowance; grind
  have scale := squared_le (show 0 ≤ 1.000001 * (7 / 4 * allowance quality - 0.000872) by grind)
    (show 1.000001 * (7 / 4 * allowance quality - 0.000872) ≤ 7 / 4 * allowance quality by grind)
  have paid : total ((List.range 64).map fun k => waveOf r k ^ 2) ≤ 64 * (7 / 4 * allowance quality - 0.000872) ^ 2 :=
    remaining_within s bound
  change 1.000001 * along 64 r r ≤ _
  grind

theorem enough_visible {a m lost : Rat} (count : 0 ≤ m) (fits : m ≤ 64)
    (bound : lost ≤ m * (7 / 4 * a) ^ 2) : FitsDetail a m lost := by
  let k := 7 / 4 * a - 1
  have small : lost - 64 - k ^ 2 * m ≤ 2 * k * m := by unfold k; grind
  rcases (Rat.le_total : lost - 64 - k ^ 2 * m ≤ 0 ∨ 0 ≤ lost - 64 - k ^ 2 * m) with h | h
  · exact .inl h
  · have hh := Rat.mul_le_mul_of_nonneg_right fits (Rat.mul_nonneg (square_positive k) count)
    exact .inr (Rat.le_trans (squared_le h small) (by grind))

/-- Only a proportion of the residual energy belongs to visible pixels.
    The inequality allows those pixels to have the same mean square
    residual as the whole square. -/
def Proportional (p : Loss.Plane) (x y : Nat) (e q : Nat → Rat) : Prop :=
  let r := residual p x y e q
  let whole := fun i => e i - q i
  64 * along 64 r r ≤ (visible p x y).size * along 64 whole whole

theorem Right.edge {quality : Nat} {color : Bool} {v : Nat → Rat} {decoded : Nat → Int}
    (right : Right quality color v decoded) :
    ∃ shown : Nat → Rat, (∀ i, i < 64 → meant true (clip (decoded i) + 128) (shown i + 128) = true) ∧
      let e := fun i => shown i - v i
      let q := roundingField quality color v e
      ∀ (p : Loss.Plane) (x y : Nat), p.color = color → Reads p x y v e → Proportional p x y e q →
        distance (total ((List.range 64).map (residual p x y e q))) 0 ≤ 64 * allowance quality →
        Passes (p.square quality x y (samplesOf (fillCut p x y e q))) := by
  obtain ⟨s, rfl, same, bound, _⟩ := right
  refine ⟨s.shown, fun i hi => means_sample (same i hi), ?_⟩
  intro e q p x y plane reads share mean
  have free : Free quality p.color s.source q := by rw [plane]; exact rounding_free _ _ _ _
  refine reads.cut free mean ?_
  have m : 0 ≤ ((visible p x y).size : Rat) := by exact_mod_cast Nat.zero_le _
  have n : ((visible p x y).size : Rat) ≤ 64 := by exact_mod_cast visible_size p x y
  apply enough_visible m n
  have all := Rat.mul_le_mul_of_nonneg_left (whole_cost s bound) m
  change 64 * along 64 (residual p x y e q) (residual p x y e q) ≤
    (visible p x y).size * along 64 (remaining quality color s) (remaining quality color s) at share
  change 1.000001 * along 64 (residual p x y e q) (residual p x y e q) ≤ _
  grind

end Kotsubu.Spec.JpegWritten
