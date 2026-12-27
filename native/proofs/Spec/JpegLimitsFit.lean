import Spec.JpegLimits

/-! # No square of a JPEG file loses too much

The calculation of JpegLimits.lean for each of the 100 qualities, for brightness and colors. -/

namespace Kotsubu.Spec.JpegLimits

/-- Ten qualities at once. With more, the kernel needs too much memory. -/
def ten (first : Nat) (color : Bool) : Bool :=
  (List.range 10).all fun q => nowNat (10 * first + q + 1) fun quality => quickFits quality color && quickMeanFits quality color

theorem bright_0 : ten 0 false = true := by decide +kernel
theorem bright_1 : ten 1 false = true := by decide +kernel
theorem bright_2 : ten 2 false = true := by decide +kernel
theorem bright_3 : ten 3 false = true := by decide +kernel
theorem bright_4 : ten 4 false = true := by decide +kernel
theorem bright_5 : ten 5 false = true := by decide +kernel
theorem bright_6 : ten 6 false = true := by decide +kernel
theorem bright_7 : ten 7 false = true := by decide +kernel
theorem bright_8 : ten 8 false = true := by decide +kernel
theorem bright_9 : ten 9 false = true := by decide +kernel
theorem colors_0 : ten 0 true = true := by decide +kernel
theorem colors_1 : ten 1 true = true := by decide +kernel
theorem colors_2 : ten 2 true = true := by decide +kernel
theorem colors_3 : ten 3 true = true := by decide +kernel
theorem colors_4 : ten 4 true = true := by decide +kernel
theorem colors_5 : ten 5 true = true := by decide +kernel
theorem colors_6 : ten 6 true = true := by decide +kernel
theorem colors_7 : ten 7 true = true := by decide +kernel
theorem colors_8 : ten 8 true = true := by decide +kernel
theorem colors_9 : ten 9 true = true := by decide +kernel

theorem each_ten (first : Nat) (h : first < 10) (color : Bool) : ten first color = true :=
  match first, color with
  | 0, false => bright_0
  | 1, false => bright_1
  | 2, false => bright_2
  | 3, false => bright_3
  | 4, false => bright_4
  | 5, false => bright_5
  | 6, false => bright_6
  | 7, false => bright_7
  | 8, false => bright_8
  | 9, false => bright_9
  | 0, true => colors_0
  | 1, true => colors_1
  | 2, true => colors_2
  | 3, true => colors_3
  | 4, true => colors_4
  | 5, true => colors_5
  | 6, true => colors_6
  | 7, true => colors_7
  | 8, true => colors_8
  | 9, true => colors_9
  | n + 10, _ => by omega

/-- For every quality: the mean of a square is right, and no square loses more than it may, whatever the picture is. -/
theorem all_fit (quality : Nat) (from1 : 1 ≤ quality) (to100 : quality ≤ 100) (color : Bool) :
    fits quality color = true ∧ meanFits quality color = true := by
  have h := each_ten ((quality - 1) / 10) (by omega) color
  rw [ten, List.all_eq_true] at h
  have h := h ((quality - 1) % 10) (List.mem_range.2 (by omega))
  rw [nowNat_eq, show 10 * ((quality - 1) / 10) + (quality - 1) % 10 + 1 = quality by omega, Bool.and_eq_true, quickFits_eq, quickMeanFits_eq] at h
  exact h

end Kotsubu.Spec.JpegLimits
