import Spec.JpegLimits
import Spec.Meaning

/-! # Squares of a JPEG file with samples behind white and black

A decoder shows white for each value above 255. So the writer lets such samples get larger if that needs fewer bits, and
black ones smaller. Then it looks at the levels that the file gets: `square_stays()` in jpeg-writer.c. This file proves
that its answer is enough. If it says yes, the square keeps two rules of the definition: no more than 1.75 allowances
are lost beyond half steps of the standard, and the mean is at most an allowance off.

The numbers of this check aren't exact. How far they are off is proven for the compiled code (native/test/formulas.mjs):
- `jpeg_strengths` and `jpeg_behind`: the waves of the samples, and of what is behind white and black.
- `jpeg_values`: the values of the levels, which only have to say what is behind white and black.
- `jpeg_losses`: what is subtracted from what.
native/test/readers/jpeg-limits.mjs adds these errors up: 0.45 as the root of the mean square, and 0.3 for the first wave.

A square is a list of waves here. They are orthogonal and have the size 1 in T.81, so sums of squares are the same for the
waves and for the 64 values (`parseval` in Meaning.lean). -/

namespace Kotsubu.Spec.JpegPushed

variable {α : Type} {waves : List α}

def size (x : Rat) : Rat := max x (-x)

/-- What a wave of the picture loses if it's off by so much: only what is beyond half a step of the standard counts, and
    beyond the wave itself. -/
def beyond (half wave off : Rat) : Rat := max 0 (size off - min (size wave) half)

/-- The root of the mean square is at most `most`. -/
def Within (waves : List α) (f : α → Rat) (most : Rat) : Prop := total (waves.map fun k => f k ^ 2) ≤ waves.length * most ^ 2

theorem size_squared (x : Rat) : size x ^ 2 = x ^ 2 := by unfold size; grind

theorem squared_le {a b : Rat} (positive : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have := Rat.mul_le_mul_of_nonneg_left h positive
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans positive h)
  grind

theorem square_positive (a : Rat) : 0 ≤ a ^ 2 := by
  rcases (Rat.le_total : 0 ≤ a ∨ a ≤ 0) with h | h
  · have := Rat.mul_nonneg h h
    grind
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind)
    grind

theorem inverse_positive {a : Rat} (h : 0 < a) : 0 ≤ a⁻¹ := by
  rcases (Rat.le_total : 0 ≤ a⁻¹ ∨ a⁻¹ ≤ 0) with positive | negative
  · exact positive
  · have := Rat.mul_nonneg (a := -a⁻¹) (b := a) (by grind) (Rat.le_of_lt h)
    grind

theorem Within.less {f g : α → Rat} {most : Rat} (h : Within waves g most) (less : ∀ k ∈ waves, 0 ≤ f k ∧ f k ≤ g k) : Within waves f most :=
  Rat.le_trans (total_le _ _ _ fun k hk => squared_le (less k hk).1 (less k hk).2) h

theorem Within.size {f : α → Rat} {most : Rat} (h : Within waves f most) : Within waves (fun k => size (f k)) most := by
  simpa only [Within, size_squared] using h

/-- (f + g)² ≤ (r + s) (f² / r + g² / s), because (s f - r g)² isn't negative. -/
theorem sum_squared (f g : Rat) {r s : Rat} (hr : 0 < r) (hs : 0 < s) : (f + g) ^ 2 ≤ (r + s) / r * f ^ 2 + (r + s) / s * g ^ 2 := by
  have positive : 0 ≤ (s * f - r * g) ^ 2 / (r * s) :=
    Rat.mul_nonneg (square_positive _) (inverse_positive (Rat.mul_pos hr hs))
  have : (r + s) / r * f ^ 2 + (r + s) / s * g ^ 2 - (f + g) ^ 2 = (s * f - r * g) ^ 2 / (r * s) := by grind
  grind

/-- The triangle inequality, without roots -/
theorem Within.add {f g : α → Rat} {r s : Rat} (hr : 0 < r) (hs : 0 < s) (hf : Within waves f r) (hg : Within waves g s) :
    Within waves (fun k => f k + g k) (r + s) := by
  unfold Within at *
  have each := total_le waves (fun k => (f k + g k) ^ 2) (fun k => (r + s) / r * f k ^ 2 + (r + s) / s * g k ^ 2)
    fun k _ => sum_squared (f k) (g k) hr hs
  rw [total_add, total_mul, total_mul] at each
  have positive {t : Rat} (ht : 0 < t) : 0 ≤ (r + s) / t :=
    Rat.mul_nonneg (by grind) (inverse_positive ht)
  have one := Rat.mul_le_mul_of_nonneg_left hf (positive hr)
  have two := Rat.mul_le_mul_of_nonneg_left hg (positive hs)
  have : (r + s) / r * (waves.length * r ^ 2) + (r + s) / s * (waves.length * s ^ 2) = waves.length * (r + s) ^ 2 := by grind
  grind

/-- Between two lists that are within a limit, everything is. -/
theorem Within.between {f g : α → Rat} {most t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hf : Within waves f most) (hg : Within waves g most) :
    Within waves (fun k => (1 - t) * f k + t * g k) most := by
  unfold Within at *
  have each := total_le waves (fun k => ((1 - t) * f k + t * g k) ^ 2) (fun k => (1 - t) * f k ^ 2 + t * g k ^ 2) fun k _ => by
    have := Rat.mul_nonneg (Rat.mul_nonneg h0 (show 0 ≤ 1 - t by grind)) (square_positive (f k - g k))
    grind
  rw [total_add, total_mul, total_mul] at each
  have one := Rat.mul_le_mul_of_nonneg_left hf (show 0 ≤ 1 - t by grind)
  have two := Rat.mul_le_mul_of_nonneg_left hg h0
  grind

theorem beyond_positive (half wave off : Rat) : 0 ≤ beyond half wave off := by unfold beyond; grind

/-- Errors of the wave count once, and those of what it's off by. That is twice for a wave that is subtracted. -/
theorem beyond_near {half less wave near off other : Rat} (h : less ≤ half) :
    beyond half wave off ≤ beyond less near other + size (wave - near) + size (off - other) := by
  unfold beyond size; grind

theorem beyond_between {half wave off part t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    beyond half wave (off - t * part) ≤ (1 - t) * beyond half wave off + t * beyond half wave (off - part) := by
  have weigh {x y : Rat} (hx : x ≤ beyond half wave off) (hy : y ≤ beyond half wave (off - part)) :
      (1 - t) * x + t * y ≤ (1 - t) * beyond half wave off + t * beyond half wave (off - part) := by
    have := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 - t by grind)
    have := Rat.mul_le_mul_of_nonneg_left hy h0
    grind
  have none := weigh (beyond_positive ..) (beyond_positive ..)
  have zero := @weigh 0 0 (beyond_positive ..) (beyond_positive ..)
  have above := @weigh (off - min (size wave) half) (off - part - min (size wave) half) (by unfold beyond size; grind) (by unfold beyond size; grind)
  have below := @weigh (-off - min (size wave) half) (-(off - part) - min (size wave) half) (by unfold beyond size; grind) (by unfold beyond size; grind)
  generalize (1 - t) * beyond half wave off + t * beyond half wave (off - part) = all at *
  have a : off - t * part - min (size wave) half ≤ all := by grind
  have b : -(off - t * part) - min (size wave) half ≤ all := by grind
  have c : 0 ≤ all := by grind
  unfold beyond
  generalize min (size wave) half = least at *
  unfold size
  grind

/-- What the check allows: `rest` in `prepare_division()`, for each of the 64 values -/
def rest (quality : Nat) : Rat := JpegLimits.left quality - 45 / 100

theorem rest_positive (quality : Nat) : 0 < rest quality := by
  have : 3 / 2 ≤ allowance quality := by unfold allowance; grind
  unfold rest JpegLimits.left
  grind

/-- The most that the check counts for a wave. A square with such a wave always loses too much. -/
def largest : Rat := 4095 / 16

theorem part_le (f : α → Rat) (positive : ∀ k, 0 ≤ f k) {k : α} (h : k ∈ waves) : f k ≤ total (waves.map f) := by
  induction waves with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons, total_cons]
    have all : 0 ≤ total (l.map f) := by
      have := total_le l (fun _ => 0) f fun x _ => positive x
      rwa [total_zero] at this
    rcases List.mem_cons.mp h with rfl | h
    · grind
    · have := ih h
      have := positive a
      grind

theorem nothing_cut {lost : α → Rat} {most : Rat} (many : waves.length = 64) (positive : 0 ≤ most) (small : most < 31)
    (h : Within waves (fun k => min (lost k) largest) most) : Within waves lost most := by
  have each (k) (hk : k ∈ waves) : min (lost k) largest = lost k := by
    have one := part_le (fun k => min (lost k) largest ^ 2) (fun k => square_positive _) hk
    have all : most ^ 2 ≤ 31 ^ 2 := squared_le positive (Rat.le_of_lt small)
    unfold Within at h
    rw [many] at h
    by_cases large : lost k ≤ largest
    · grind
    · exfalso
      have cut : min (lost k) largest = largest := by grind
      have one : largest ^ 2 ≤ _ := cut ▸ one
      have two := Rat.le_trans one h
      have number : largest ^ 2 = 16769025 / 256 := by unfold largest; grind
      rw [number, show (((64 : Nat) : Rat)) = 64 from rfl] at two
      grind
  have same : (waves.map fun k => min (lost k) largest ^ 2) = waves.map fun k => lost k ^ 2 :=
    List.map_congr_left fun k hk => by rw [each k hk]
  unfold Within at *
  rwa [same] at h

/-- **What a square loses.** `picture` are its waves, and `sample` those of the writer's samples. `file` is
    what the levels stand for, maybe without a part that is behind white and black, and `shown` what a decoder makes of it.
    If the check finds `lost`, and is precise to 0.45, the square loses at most 1.75 allowances. -/
theorem loses_little {quality : Nat} {half picture sample file shown lost error : α → Rat}
    (samples : Within waves (fun k => picture k - sample k) (52 / 100)) (rounded : Within waves (fun k => shown k - file k) (1 / 2))
    (check : Within waves lost (rest quality)) (precise : Within waves error (45 / 100))
    (near : ∀ k ∈ waves, beyond (half k) (sample k) (file k - sample k) ≤ lost k + error k) :
    Within waves (fun k => beyond (half k) (picture k) (shown k - picture k)) (7 / 4 * allowance quality) := by
  have all := ((check.add (rest_positive quality) (by grind) precise).add (by have := rest_positive quality; grind) (by grind)
    ((samples.size.add (by grind) (by grind) samples.size).add (by grind) (by grind) rounded.size))
  have sum : rest quality + 45 / 100 + (52 / 100 + 52 / 100 + 1 / 2) = 7 / 4 * allowance quality := by
    unfold rest JpegLimits.left; grind
  rw [sum] at all
  refine all.less fun k hk => ⟨beyond_positive .., ?_⟩
  have one := near k hk
  have two : beyond (half k) (picture k) (shown k - picture k) ≤ _ :=
    beyond_near (near := sample k) (other := file k - sample k) Rat.le_refl
  have three : size (shown k - picture k - (file k - sample k)) ≤ size (picture k - sample k) + size (shown k - file k) := by
    unfold size; grind
  grind

/-- The check looks at the values of the levels, and at those without the part behind white and black. If both don't lose too
    much, nothing between them does. -/
theorem loses_little_between {quality : Nat} {half picture sample file behind shown lost other error : α → Rat} {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (samples : Within waves (fun k => picture k - sample k) (52 / 100))
    (rounded : Within waves (fun k => shown k - (file k - t * behind k)) (1 / 2))
    (check : Within waves lost (rest quality)) (check_other : Within waves other (rest quality)) (precise : Within waves error (45 / 100))
    (near : ∀ k ∈ waves, beyond (half k) (sample k) (file k - sample k) ≤ lost k + error k)
    (near_other : ∀ k ∈ waves, beyond (half k) (sample k) (file k - behind k - sample k) ≤ other k + error k) :
    Within waves (fun k => beyond (half k) (picture k) (shown k - picture k)) (7 / 4 * allowance quality) := by
  refine loses_little samples rounded (check.between h0 h1 check_other) precise fun k hk => ?_
  have between := beyond_between (half := half k) (wave := sample k) (off := file k - sample k) (part := behind k) h0 h1
  have one := Rat.mul_le_mul_of_nonneg_left (near k hk) (show 0 ≤ 1 - t by grind)
  have two := near_other k hk
  rw [show file k - behind k - sample k = file k - sample k - behind k by grind] at two
  have two := Rat.mul_le_mul_of_nonneg_left two h0
  rw [show file k - t * behind k - sample k = file k - sample k - t * behind k by grind]
  grind

/-- **The mean of a square.** The mean of what is shown is off by what the check finds for the first wave, by its errors, and by those of
    samples and of the decoder. A wave is 8 times as large. -/
theorem mean_near {quality : Nat} {picture sample file shown found : Rat} (samples : distance picture sample ≤ 52 / 100)
    (rounded : distance shown file ≤ 1 / 2) (precise : distance (file - sample) found ≤ 3 / 10 / 8)
    (check : size found ≤ allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8) : distance shown picture ≤ allowance quality := by
  rw [distance_le] at *
  unfold size at check
  grind

/-- If one way is too dark and the other one too bright, some way between them has the right mean. -/
theorem mean_between {mean other : Rat} (h : mean < 0 ∧ 0 ≤ other ∨ 0 ≤ mean ∧ other < 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ mean - t * (mean - other) = 0 := by
  have apart : mean - other ≠ 0 := by grind
  refine ⟨mean / (mean - other), ?_, ?_, by grind⟩
  · rcases h with h | h
    · have := Rat.mul_nonneg (show 0 ≤ -mean by grind) (inverse_positive (show 0 < other - mean by grind))
      have : mean / (mean - other) = -mean * (other - mean)⁻¹ := by grind
      grind
    · have := Rat.mul_nonneg h.1 (inverse_positive (show 0 < mean - other by grind))
      grind
  · rcases h with h | h
    · have := Rat.mul_nonneg h.2 (inverse_positive (show 0 < other - mean by grind))
      have : 1 - mean / (mean - other) = other * (other - mean)⁻¹ := by grind
      grind
    · have := Rat.mul_nonneg (show 0 ≤ -other by grind) (inverse_positive (show 0 < mean - other by grind))
      have : 1 - mean / (mean - other) = -other * (mean - other)⁻¹ := by grind
      grind

end Kotsubu.Spec.JpegPushed
