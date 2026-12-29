import Spec.AreasFollowed

/-! # A nonempty row of weights

For an ordinary reduction take the source sample at the middle of the new one. At least
half of that source sample is covered. For a sparse reduction take the sample at the first
of the 64 midpoints. A point on an edge belongs to the sample starting there.

The windows and weights below are translated from areas.c. The bounds on the sizes and
the machine arithmetic are checked separately by the memory proofs. -/

namespace Kotsubu.Spec.Areas

open Followed

private theorem division {v d : Int} (pos : 0 < d) :
    (v / d) * d ≤ v ∧ v < (v / d + 1) * d := by
  exact ⟨(Int.le_ediv_iff_mul_le pos).mp (Int.le_refl _),
    (Int.ediv_lt_iff_lt_mul pos).mp (by omega)⟩

/-- Neither end of a real window needs to be clamped. -/
theorem window {a : Followed.Areas} {i : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (first : 0 ≤ i) (last : i < a.dst) :
    areasWindow a i =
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

/-- A sample belongs to the window just when the two intervals have a positive overlap. -/
theorem overlap {a : Followed.Areas} {i j : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (first : 0 ≤ i) (last : i < a.dst) :
    let rows := areasWindow a i
    rows.start ≤ j ∧ j < rows.«end» ↔
      i * a.src < (j + 1) * a.dst ∧ j * a.dst < (i + 1) * a.src := by
  rw [window dest size first last]
  have begin := Int.ediv_lt_iff_lt_mul (a := i * a.src) (b := j + 1) dest
  have finish := Int.le_ediv_iff_mul_le (a := j + 1) (b := (i + 1) * a.src + a.dst - 1) dest
  rw [Int.add_mul j 1, Int.one_mul] at begin finish ⊢
  dsimp only
  omega

/-- The last input row is needed for the last output row. When comparing rows for reuse,
    the filter allows a ratio up to four, so the two partial rows still fit with the rest. -/
theorem limits {a : Followed.Areas} {i : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (first : 0 ≤ i) (last : i < a.dst) :
    let rows := areasWindow a i
    (i + 1 = a.dst → rows.«end» = a.src) ∧
      (a.src ≤ 4 * a.dst → rows.«end» - rows.start ≤ 5) := by
  rw [window dest size first last]
  dsimp only
  constructor
  · intro final
    rw [final, Int.mul_comm a.dst a.src]
    have low := (Int.le_ediv_iff_mul_le dest).mpr
      (show a.src * a.dst ≤ a.src * a.dst + a.dst - 1 by omega)
    have high := (Int.ediv_lt_iff_lt_mul dest).mpr
      (show a.src * a.dst + a.dst - 1 < (a.src + 1) * a.dst by rw [Int.add_mul, Int.one_mul]; omega)
    omega
  · intro small
    have lower := (division (v := i * a.src) dest).2
    rw [Int.add_mul, Int.one_mul] at lower
    have upper : ((i + 1) * a.src + a.dst - 1) / a.dst < i * a.src / a.dst + 6 := by
      rw [Int.ediv_lt_iff_lt_mul dest, Int.add_mul i 1, Int.one_mul, Int.add_mul]
      omega
    omega

/-- The count is past point k just when the point is strictly before this place. -/
theorem before_point {a : Followed.Areas} {place k : Int} (src : 0 < a.src) (sparse : a.points = 64)
    (inside : 0 ≤ place) (first : 0 ≤ k) :
    k < pointsBefore a place ↔ (2 * k + 1) * a.src < 128 * place := by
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
    0 < between 0 v limit := by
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
    0 < areasWeight a i j sum := by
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
      0 < (if a.points ≠ 0 then (pointsBefore a hi - pointsBefore a lo) * a.whole
           else ((hi - lo) * a.whole + a.dst.tdiv 2).tdiv a.dst) := by
    rcases mode with plain | sparse
    · rw [ite_eq_right (by omega)]
      apply rounded dest full
      simp only [witness, plain, ite_true] at left right
      unfold lo hi last start
      (repeat' split) <;> omega
    · rw [ite_eq_left (by omega)]
      simp only [witness, sparse, show (64 : Int) ≠ 0 by decide, ite_false] at covered
      have low := before_point (a := a) (place := lo) (k := 0) (by omega) sparse covered.1 (by decide)
      have high := before_point (a := a) (place := hi) (k := 0) (by omega) sparse (by omega) (by decide)
      simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at low high
      exact Int.mul_pos (by omega) full
  have some : lo < hi := by omega
  simp only [areasWeight, decide_eq_true_eq, bne_iff_ne]
  split
  · exact clipped full (by omega)
  · rw [ite_eq_right (show ¬lo ≥ hi by omega)]
    exact clipped weight (by omega)

/-- Every output row has a source row in its window with positive weight. Even after
    earlier weights have been added, this row counts unless the sum is already full. -/
theorem positive_row {a : Followed.Areas} {i : Int} (dest : 0 < a.dst) (size : a.dst ≤ a.src)
    (full : 0 < a.whole) (limit : a.whole ≤ a.most) (mode : a.points = 0 ∨ a.points = 64)
    (first : 0 ≤ i) (last : i < a.dst) :
    let rows := areasWindow a i
    ∃ j, rows.start ≤ j ∧ j < rows.«end» ∧ 0 < areasWeight a i j 0 ∧
      ∀ sum : Int, sum < a.most → 0 < areasWeight a i j sum := by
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
    contains_weight dest size full room mode low high
  rw [window dest size first last]
  exact ⟨j, show i * a.src / a.dst ≤ j by omega,
    show j < ((i + 1) * a.src + a.dst - 1) / a.dst by omega, positive 0 (by omega), positive⟩

/-- Before clipping to the room left in the sum, the weight in a window is never
    negative. Partial source samples can have weight zero, including in a sparse row. -/
theorem in_window {a : Followed.Areas} {i j sum : Int}
    (dest : 0 < a.dst) (size : a.dst ≤ a.src) (full : 0 < a.whole)
    (mode : a.points = 0 ∨ a.points = 64) (first : 0 ≤ i) (last : i < a.dst)
    (left : (areasWindow a i).start ≤ j) (right : j < (areasWindow a i).«end») :
    let start := j * a.dst - i * a.src
    let lo := if start > 0 then start else 0
    let hi := if start + a.dst < a.src then start + a.dst else a.src
    let weight :=
      if a.points ≠ 0 then (pointsBefore a hi - pointsBefore a lo) * a.whole
      else ((hi - lo) * a.whole + a.dst.tdiv 2).tdiv a.dst
    lo < hi ∧ 0 ≤ weight ∧ areasWeight a i j sum =
      between 0 (if a.points = 0 ∧ 0 ≤ start ∧ start + a.dst ≤ a.src then a.whole else weight) (a.most - sum) := by
  obtain ⟨below, above⟩ := (overlap dest size first last).mp ⟨left, right⟩
  rw [Int.add_mul, Int.one_mul] at below above
  intro start lo hi weight
  have some : lo < hi := by unfold lo hi start; (repeat' split) <;> omega
  refine ⟨some, ?_, ?_⟩
  · unfold weight
    split
    · have sparse : a.points = 64 := by omega
      have more : pointsBefore a lo ≤ pointsBefore a hi := by
        unfold pointsBefore
        rw [sparse]
        apply Int.tdiv_le_tdiv (by decide)
        have := Int.tdiv_le_tdiv (show 0 < a.src by omega)
          (show 2 * 64 * lo - 1 ≤ 2 * 64 * hi - 1 by omega)
        omega
      exact Int.mul_nonneg (by omega) (by omega)
    · have prod := Int.mul_nonneg (show 0 ≤ hi - lo by omega) (show 0 ≤ a.whole by omega)
      have half := Int.tdiv_nonneg (show 0 ≤ a.dst by omega) (show 0 ≤ (2 : Int) by decide)
      exact Int.tdiv_nonneg (by omega) (by omega)
  · simp only [areasWeight, decide_eq_true_eq, bne_iff_ne, Bool.and_eq_true, Bool.not_eq_true',
      bne_eq_false_iff_eq, and_assoc]
    rw [ite_eq_right (show ¬lo ≥ hi by omega)]
    split <;> rfl

private theorem bounded {v limit : Int} (room : 0 ≤ limit) :
    0 ≤ between 0 v limit ∧ between 0 v limit ≤ limit := by
  simp only [between, decide_eq_true_eq]
  (repeat' split) <;> omega

theorem weight_bounds {a : Followed.Areas} {i j sum : Int} (room : sum ≤ a.most) :
    0 ≤ areasWeight a i j sum ∧ areasWeight a i j sum ≤ a.most - sum := by
  have h : 0 ≤ a.most - sum := by omega
  let start := j * a.dst - i * a.src
  let lo := if 0 < start then start else 0
  let hi := if start + a.dst < a.src then start + a.dst else a.src
  simp only [areasWeight, decide_eq_true_eq, bne_iff_ne]
  split
  · exact bounded h
  · by_cases empty : lo ≥ hi
    · rw [ite_eq_left empty]
      exact ⟨Int.le_refl _, h⟩
    · rw [ite_eq_right empty]
      exact bounded h

open Followed.NextTotal

/-- The loop in next_total starts at zero. Once it has passed the witness it must
    have a positive sum, and later additions cannot lower the sum or exceed the limit. -/
theorem next_total (t : NextTotal.State) (fuel : Nat)
    (dest : 0 < t.f.y.dst) (size : t.f.y.dst ≤ t.f.y.src)
    (full : 0 < t.f.y.whole) (limit : t.f.y.whole ≤ t.f.y.most)
    (mode : t.f.y.points = 0 ∨ t.f.y.points = 64)
    (first : 0 ≤ t.f.done) (last : t.f.done < t.f.y.dst)
    (enough : let rows := areasWindow t.f.y t.f.done
              (rows.«end» - rows.start).toNat ≤ fuel) :
    0 < (run fuel t).result ∧ (run fuel t).result ≤ t.f.y.most := by
  let rows := areasWindow t.f.y t.f.done
  obtain ⟨j, low, high, good, -⟩ := positive_row dest size full limit mode first last
  let start := { t with rows := rows, sum := 0, i := rows.start }
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.f = t.f ∧ s.rows = rows ∧ 0 ≤ s.sum ∧ s.sum ≤ t.f.y.most ∧ (j < s.i → 0 < s.sum))
    (fun s => (s.rows.«end» - s.i).toNat) (by
      rintro s ⟨same, here, pos, room, passed⟩ go
      simp only [more1, decide_eq_true_eq] at go
      have bounds := weight_bounds (i := t.f.done) (j := s.i) room
      simp only [step1, same]
      refine ⟨⟨True.intro, here, by omega, by omega, ?_⟩, by omega⟩
      intro after
      by_cases zero : s.sum = 0
      · have atJ : s.i = j := by omega
        rw [atJ, zero, Int.zero_add]
        exact good
      · omega)
    fuel start ⟨rfl, rfl, Int.le_refl _, by change 0 ≤ t.f.y.most; omega, by
      change j < (areasWindow t.f.y t.f.done).start → 0 < (0 : Int)
      omega⟩ enough
  obtain ⟨⟨_, here, _, room, passed⟩, stop⟩ := all
  simp only [more1, here, rows, decide_eq_false_iff_not] at stop
  exact ⟨passed (by omega), room⟩

end Kotsubu.Spec.Areas
