import Spec.AreasFollowed

/-! # A nonempty row of weights

For an ordinary reduction take the source sample at the middle of the new one. At least
half of that source sample is covered. For a sparse reduction take the sample at the first
of the 64 midpoints. A point on an edge belongs to the sample starting there.

The windows and weights below are translated from areas.c. The bounds on the sizes and
the machine arithmetic are checked separately by the memory proofs. -/

namespace Kotsubu.Spec.Areas

open Followed

variable (any : Followed.Any) (s : State)

private theorem division {v d : Int} (pos : 0 < d) :
    (v / d) * d ≤ v ∧ v < (v / d + 1) * d := by
  exact ⟨(Int.le_ediv_iff_mul_le pos).mp (Int.le_refl _),
    (Int.ediv_lt_iff_lt_mul pos).mp (by omega)⟩

/-- Neither end of a real window needs to be clamped. -/
theorem window {a : Followed.Areas} {i : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (first : 0 ≤ i) (last : i < a.dst) :
    areasWindow any s a i =
      ⟨i * a.src / a.dst, ((i + 1) * a.src + a.dst - 1) / a.dst⟩ := by
  have src : 0 < a.src := by omega
  have left := Int.mul_nonneg first (show 0 ≤ a.src by omega)
  have right := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ a.dst by omega) (show 0 ≤ a.src by omega)
  rw [Int.mul_comm a.dst a.src] at right
  have more : (i + 1) * a.src = i * a.src + a.src := by rw [Int.add_mul, Int.one_mul]
  have lower : 0 ≤ i * a.src / a.dst := Int.ediv_nonneg left (by omega)
  have before : i * a.src / a.dst < ((i + 1) * a.src + a.dst - 1) / a.dst := by
    have := (division (v := i * a.src) dest).1
    have step := (Int.le_ediv_iff_mul_le dest).mpr
      (show (i * a.src / a.dst + 1) * a.dst ≤ (i + 1) * a.src + a.dst - 1 by rw [Int.add_mul, Int.one_mul]; omega)
    omega
  have upper : ((i + 1) * a.src + a.dst - 1) / a.dst < a.src + 1 := by
    rw [Int.ediv_lt_iff_lt_mul dest, Int.add_mul a.src 1, Int.one_mul]
    omega
  have endPos : 0 ≤ (i + 1) * a.src + a.dst - 1 := by omega
  simp only [areasWindow, between, Int.tdiv_eq_ediv_of_nonneg left, Int.tdiv_eq_ediv_of_nonneg endPos,
    decide_eq_true_eq]
  congr 1 <;> (repeat' split) <;> omega

/-- The count is past point k just when the point is strictly before this place. -/
theorem before_point {a : Followed.Areas} {place k : Int} (src : 0 < a.src) (sparse : a.points = 64)
    (inside : 0 ≤ place) (first : 0 ≤ k) :
    k < pointsBefore any s a place ↔ (2 * k + 1) * a.src < 128 * place := by
  simp only [pointsBefore, sparse, show (2 : Int) * 64 = 128 from rfl]
  by_cases empty : place = 0
  · subst place
    have no := Int.mul_nonneg (show 0 ≤ 2 * k + 1 by omega) (show 0 ≤ a.src by omega)
    have one : 0 ≤ (1 : Int).tdiv a.src := Int.tdiv_nonneg (by decide) (by omega)
    have limit : (1 : Int).tdiv a.src ≤ 1 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]
      have more : (1 : Int) / a.src < 2 := (Int.ediv_lt_iff_lt_mul src).mpr (by omega)
      omega
    rw [Int.mul_zero, Int.zero_sub, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  have above : 0 ≤ 128 * place - 1 := by omega
  have low := Int.ediv_nonneg above (show 0 ≤ a.src by omega)
  rw [Int.tdiv_eq_ediv_of_nonneg above, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have step : 2 * k + 1 ≤ (128 * place - 1) / a.src ↔ (2 * k + 1) * a.src ≤ 128 * place - 1 :=
    Int.le_ediv_iff_mul_le src
  omega

private theorem clipped {v limit : Int} (pos : 0 < v) (room : 0 < limit) :
    0 < between any s 0 v limit := by
  simp only [between, decide_eq_true_eq]
  (repeat' split) <;> omega

private theorem rounded {width whole dst : Int} (dest : 0 < dst) (full : 0 < whole)
    (half : dst ≤ 2 * width) : 0 < (width * whole + dst.tdiv 2).tdiv dst := by
  have enough := Int.mul_le_mul_of_nonneg_left (show 1 ≤ whole by omega) (show 0 ≤ width by omega)
  rw [Int.mul_one] at enough
  rw [Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ dst by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have : 1 ≤ (width * whole + dst / 2) / dst := by
    rw [Int.le_ediv_iff_mul_le dest, Int.one_mul]
    omega
  omega

/-- The witness is at half the window or at the first of 64 equal intervals' midpoints.
    Coordinates in a window are measured in 128ths, so both positions are integral. -/
private def witness (a : Followed.Areas) : Int := if a.points = 0 then 64 * a.src else a.src

private theorem contains_weight {a : Followed.Areas} {i j sum : Int}
    (dest : 0 < a.dst) (size : a.dst ≤ a.src) (full : 0 < a.whole) (room : sum < a.most)
    (mode : a.points = 0 ∨ a.points = 64)
    (left : 128 * (j * a.dst - i * a.src) ≤ witness a)
    (right : witness a < 128 * (j * a.dst - i * a.src + a.dst)) :
    0 < areasWeight any s a i j sum := by
  let start := j * a.dst - i * a.src
  let last := start + a.dst
  let lo := if 0 < start then start else 0
  let hi := if last < a.src then last else a.src
  have covered : 0 ≤ lo ∧ 128 * lo ≤ witness a ∧ witness a < 128 * hi := by
    change 128 * start ≤ witness a at left
    change witness a < 128 * last at right
    have bounds : 0 ≤ witness a ∧ witness a < 128 * a.src := by unfold witness; split <;> omega
    unfold lo hi
    (repeat' split) <;> omega
  have weight :
      0 < (if a.points ≠ 0 then (pointsBefore any s a hi - pointsBefore any s a lo) * a.whole
           else ((hi - lo) * a.whole + a.dst.tdiv 2).tdiv a.dst) := by
    rcases mode with plain | sparse
    · rw [ite_eq_right (by omega)]
      apply rounded dest full
      simp only [witness, plain, ite_true] at left right
      unfold lo hi last start
      (repeat' split) <;> omega
    · rw [ite_eq_left (by omega)]
      simp only [witness, sparse, show (64 : Int) ≠ 0 by decide, ite_false] at covered
      have low := before_point any s (a := a) (place := lo) (k := 0) (by omega) sparse covered.1 (by decide)
      have high := before_point any s (a := a) (place := hi) (k := 0) (by omega) sparse (by omega) (by decide)
      simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at low high
      exact Int.mul_pos (by omega) full
  have some : lo < hi := by omega
  simp only [areasWeight, decide_eq_true_eq, bne_iff_ne]
  split
  · exact clipped any s full (by omega)
  · rw [ite_eq_right (show ¬lo ≥ hi by omega)]
    exact clipped any s weight (by omega)

/-- Every output row has a source row in its window with positive weight. Even after
    earlier weights have been added, this row counts unless the sum is already full. -/
theorem positive_row {a : Followed.Areas} {i : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (full : 0 < a.whole) (limit : a.whole ≤ a.most) (mode : a.points = 0 ∨ a.points = 64)
    (first : 0 ≤ i) (last : i < a.dst) :
    let rows := areasWindow any s a i
    ∃ j, rows.start ≤ j ∧ j < rows.«end» ∧ 0 < areasWeight any s a i j 0 ∧
      ∀ sum : Int, sum < a.most → 0 < areasWeight any s a i j sum := by
  let atPoint := 128 * (i * a.src) + witness a
  let j := atPoint / (128 * a.dst)
  have pos : 0 < 128 * a.dst := by omega
  have bounds := division (v := atPoint) pos
  change j * (128 * a.dst) ≤ atPoint ∧ atPoint < (j + 1) * (128 * a.dst) at bounds
  rw [Int.add_mul, Int.one_mul, Int.mul_left_comm j 128] at bounds
  unfold atPoint at bounds
  have low : 128 * (j * a.dst - i * a.src) ≤ witness a := by omega
  have high : witness a < 128 * (j * a.dst - i * a.src + a.dst) := by omega
  have interior : 0 ≤ witness a ∧ witness a < 128 * a.src := by unfold witness; split <;> omega
  have lower : i * a.src / a.dst < j + 1 := by
    rw [Int.ediv_lt_iff_lt_mul dest, Int.add_mul, Int.one_mul]
    omega
  have upper : j + 1 ≤ ((i + 1) * a.src + a.dst - 1) / a.dst := by
    rw [Int.le_ediv_iff_mul_le dest, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
    omega
  have positive (sum : Int) (room : sum < a.most) :=
    contains_weight any s dest size full room mode low high
  rw [window any s dest size first last]
  exact ⟨j, show i * a.src / a.dst ≤ j by omega,
    show j < ((i + 1) * a.src + a.dst - 1) / a.dst by omega, positive 0 (by omega), positive⟩

end Kotsubu.Spec.Areas
