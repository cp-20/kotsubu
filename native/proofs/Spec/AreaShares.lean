import Spec.AreaWeights

/-! # What each sample contributes to an area

Measure a destination sample in src units. A source sample is dst units
wide in this scale. An ordinary weight is the covered share of a source
sample times whole, rounded to nearest with ties upwards. Sparse rows
instead count the midpoints of 64 equal parts of the destination sample.

The running sum in areas_weight is for a safety check. Show that it never
reduces a contribution, including at the last of two rounded ends. -/

namespace Kotsubu.Spec.Areas.Shares

open Followed

variable {a : Followed.Areas} {i j s x y : Int}

/-- How far into destination sample i the left edge of source sample j
    falls. The parts before and after this sample have no length in it. -/
def edge (a : Followed.Areas) (i j : Int) : Int :=
  let u := j * a.dst - i * a.src
  if 0 < u then if a.src ≤ u then a.src else u else 0

def nearest (a : Followed.Areas) (span : Int) : Int :=
  (span * a.whole + a.dst / 2) / a.dst

/-- The contribution before any check against the remaining room. -/
def contribution (a : Followed.Areas) (i j : Int) : Int :=
  let x := edge a i j
  let y := edge a i (j + 1)
  if a.points = 0 then nearest a (y - x)
  else (pointsBefore a y - pointsBefore a x) * a.whole

/-- The hypotheses on the two scales. The scale of a sparse row pays
    for 64 points. The ordinary scale pays for the exact area. -/
structure Scale (a : Followed.Areas) : Prop where
  dest : 0 < a.dst
  size : a.dst ≤ a.src
  full : 0 < a.whole
  fits : (a.points = 0 ∧ a.src * a.whole ≤ a.most * a.dst) ∨
         (a.points = 64 ∧ 64 * a.whole ≤ a.most)

/-- The sum of all the shares up to, but excluding, source sample j. -/
inductive Prefix (a : Followed.Areas) (i : Int) : Int → Int → Prop where
  | start : Prefix a i (areasWindow a i).start 0
  | next {j s : Int} (earlier : Prefix a i j s) (more : j < (areasWindow a i).«end») :
      Prefix a i (j + 1) (s + contribution a i j)

private theorem bounds (q : Scale a) (i j : Int) :
    0 ≤ edge a i j ∧ edge a i j ≤ a.src := by
  have d := q.dest
  have big := q.size
  simp only [edge]
  (repeat' split) <;> omega

private theorem edges (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (left : (areasWindow a i).start ≤ j) (right : j < (areasWindow a i).«end») :
    let u := j * a.dst - i * a.src
    edge a i j = (if 0 < u then u else 0) ∧
    edge a i (j + 1) = (if u + a.dst < a.src then u + a.dst else a.src) ∧
    edge a i j < edge a i (j + 1) := by
  obtain ⟨l, r⟩ := (overlap q.dest q.size first last).mp ⟨left, right⟩
  rw [Int.add_mul j 1, Int.one_mul] at l
  rw [Int.add_mul i 1, Int.one_mul] at r
  have d := q.dest
  have big := q.size
  simp only [edge, Int.add_mul j 1, Int.one_mul]
  (repeat' split) <;> omega

private theorem first_edge (q : Scale a) (first : 0 ≤ i) (last : i < a.dst) :
    edge a i (areasWindow a i).start = 0 := by
  have h : i * a.src / a.dst * a.dst ≤ i * a.src :=
    (Int.le_ediv_iff_mul_le q.dest).mp (Int.le_refl _)
  rw [window q.dest q.size first last]
  simp only [edge]
  (repeat' split) <;> omega

private theorem last_edge (q : Scale a) (first : 0 ≤ i) (last : i < a.dst) :
    edge a i (areasWindow a i).«end» = a.src := by
  have d := q.dest
  have big := q.size
  have h : (i + 1) * a.src + a.dst - 1 <
      (((i + 1) * a.src + a.dst - 1) / a.dst + 1) * a.dst :=
    (Int.ediv_lt_iff_lt_mul d).mp (by omega)
  rw [Int.add_mul _ 1 a.dst, Int.one_mul, Int.add_mul i 1, Int.one_mul] at h
  rw [window d big first last]
  simp only [edge, Int.add_mul i 1, Int.one_mul]
  (repeat' split) <;> omega

/-- The strict lower bound distinguishes the two ways of rounding a tie. -/
theorem half_unit (q : Scale a) (length : 0 ≤ x) :
    0 ≤ nearest a x ∧
    -a.dst < 2 * (nearest a x * a.dst - x * a.whole) ∧
    2 * (nearest a x * a.dst - x * a.whole) ≤ a.dst := by
  have d := q.dest
  have p := Int.mul_nonneg length (Int.le_of_lt q.full)
  have l : nearest a x * a.dst ≤ x * a.whole + a.dst / 2 :=
    (Int.le_ediv_iff_mul_le d).mp (Int.le_refl _)
  have r : x * a.whole + a.dst / 2 < (nearest a x + 1) * a.dst :=
    (Int.ediv_lt_iff_lt_mul d).mp (by unfold nearest; omega)
  rw [Int.add_mul, Int.one_mul] at r
  exact ⟨Int.ediv_nonneg (by omega) (by omega), by omega, by omega⟩

private theorem whole_sample (q : Scale a) : nearest a a.dst = a.whole := by
  have d := q.dest
  unfold nearest
  rw [Int.mul_comm a.dst a.whole]
  apply Int.le_antisymm
  · have h : (a.whole * a.dst + a.dst / 2) / a.dst < a.whole + 1 :=
      (Int.ediv_lt_iff_lt_mul d).mpr (by rw [Int.add_mul, Int.one_mul]; omega)
    omega
  · exact (Int.le_ediv_iff_mul_le d).mpr (by omega)

private theorem exact_edge (exactFit : a.src * a.whole = a.most * a.dst)
    (i j : Int) : ∃ k, edge a i j * a.whole = k * a.dst := by
  simp only [edge]
  split
  · split
    · exact ⟨a.most, exactFit⟩
    · refine ⟨j * a.whole - i * a.most, ?_⟩
      rw [Int.sub_mul, Int.mul_assoc i, exactFit, Int.sub_mul, Int.mul_assoc i,
        Int.mul_assoc j, Int.mul_comm a.dst a.whole, Int.mul_assoc j]
  · exact ⟨0, by simp⟩

private theorem exact_share (q : Scale a) (exactFit : a.src * a.whole = a.most * a.dst)
    (i j : Int) :
    nearest a (edge a i (j + 1) - edge a i j) * a.dst =
      (edge a i (j + 1) - edge a i j) * a.whole := by
  obtain ⟨l, pl⟩ := exact_edge exactFit i (j + 1)
  obtain ⟨r, pr⟩ := exact_edge exactFit i j
  have h : (edge a i (j + 1) - edge a i j) * a.whole = (l - r) * a.dst := by
    rw [Int.sub_mul, pl, pr, Int.sub_mul]
  have d := q.dest
  unfold nearest
  rw [h]
  have below : l - r ≤ ((l - r) * a.dst + a.dst / 2) / a.dst :=
    (Int.le_ediv_iff_mul_le d).mpr (by omega)
  have above : ((l - r) * a.dst + a.dst / 2) / a.dst < l - r + 1 :=
    (Int.ediv_lt_iff_lt_mul d).mpr (by rw [Int.add_mul, Int.one_mul]; omega)
  exact congrArg (· * a.dst) (show ((l - r) * a.dst + a.dst / 2) / a.dst = l - r by omega)

private theorem points_zero (q : Scale a) : pointsBefore a 0 = 0 := by
  have src : 0 < a.src := Int.lt_of_lt_of_le q.dest q.size
  have one : 0 ≤ (1 : Int).tdiv a.src := Int.tdiv_nonneg (by decide) (by omega)
  have small : (1 : Int).tdiv a.src ≤ 1 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]
    have less : (1 : Int) / a.src < 2 := (Int.ediv_lt_iff_lt_mul src).mpr (by omega)
    omega
  unfold pointsBefore
  rw [Int.mul_zero, Int.zero_sub, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

private theorem points_nonneg (q : Scale a) (sparse : a.points = 64) (lo : 0 ≤ x) :
    0 ≤ pointsBefore a x := by
  have src : 0 < a.src := Int.lt_of_lt_of_le q.dest q.size
  by_cases h : x = 0
  · rw [h, points_zero q]
    exact Int.le_refl _
  simp only [pointsBefore, sparse, show (2 : Int) * 64 = 128 from rfl]
  have pos := Int.tdiv_nonneg (show 0 ≤ 128 * x - 1 by omega) (Int.le_of_lt src)
  exact Int.tdiv_nonneg (by omega) (by decide)

/-- These are exactly the 64 midpoints strictly before x. The k-th one
    belongs to the sample on its right if it is on a boundary. -/
theorem points (q : Scale a) (sparse : a.points = 64) (lo : 0 ≤ x) (hi : x ≤ a.src) :
    0 ≤ pointsBefore a x ∧ pointsBefore a x ≤ 64 ∧
      ∀ k, 0 ≤ k → (k < pointsBefore a x ↔ (2 * k + 1) * a.src < 128 * x) := by
  have src := Int.lt_of_lt_of_le q.dest q.size
  have at64 := before_point src sparse lo (show (0 : Int) ≤ 64 by decide)
  exact ⟨points_nonneg q sparse lo, by omega, fun _ first => before_point src sparse lo first⟩

private theorem points_order (q : Scale a) (sparse : a.points = 64)
    (lo : 0 ≤ x) (step : x ≤ y) : pointsBefore a x ≤ pointsBefore a y := by
  have src := Int.lt_of_lt_of_le q.dest q.size
  have h : 0 ≤ y := by omega
  have p := points_nonneg q sparse h
  have l := before_point src sparse lo p
  have r := before_point src sparse h p
  omega

/-- In the interior only the first partial contribution can have been
    rounded. At the right edge the other end might have been rounded too.
    We express the permitted error in twice the units of the area. -/
private def tolerance (a : Followed.Areas) (x : Int) :=
  if x = 0 then 0 else if x = a.src then 2 * a.dst else a.dst

private def Balanced (a : Followed.Areas) (x s : Int) : Prop :=
  0 ≤ s ∧
  (a.points = 0 →
    -tolerance a x ≤ 2 * (s * a.dst - x * a.whole) ∧
    2 * (s * a.dst - x * a.whole) ≤ tolerance a x ∧
    (a.src * a.whole = a.most * a.dst → s * a.dst = x * a.whole)) ∧
  (a.points = 64 → s = pointsBefore a x * a.whole)

private theorem Balanced.room (q : Scale a) (l : 0 ≤ x) (r : x ≤ a.src)
    (bal : Balanced a x s) : s ≤ a.most := by
  rcases q.fits with ⟨normal, fit⟩ | ⟨sparse, fit⟩
  · have d := q.dest
    have le := Int.mul_le_mul_of_nonneg_right r (Int.le_of_lt q.full)
    obtain ⟨_, close, aligned⟩ := bal.2.1 normal
    by_cases good : s ≤ a.most
    · exact good
    have late := Int.mul_le_mul_of_nonneg_right (show a.most + 1 ≤ s by omega) (Int.le_of_lt d)
    rw [Int.add_mul, Int.one_mul] at late
    have err : tolerance a x ≤ 2 * a.dst := by unfold tolerance; (repeat' split) <;> omega
    have tight := aligned (by omega)
    omega
  · rw [bal.2.2 sparse]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (points q sparse l r).2.1 (Int.le_of_lt q.full)) fit

private theorem Balanced.add (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (l : (areasWindow a i).start ≤ j) (r : j < (areasWindow a i).«end»)
    (bal : Balanced a (edge a i j) s) :
    Balanced a (edge a i (j + 1)) (s + contribution a i j) := by
  obtain ⟨left, right, width⟩ := edges q first last l r
  obtain ⟨lx, hx⟩ := bounds q i j
  obtain ⟨ly, hy⟩ := bounds q i (j + 1)
  have d := q.dest
  have nonneg := bal.1
  rcases q.fits with ⟨normal, fit⟩ | ⟨sparse, fit⟩
  · simp only [contribution, normal, ite_true]
    obtain ⟨below, above, aligned⟩ := bal.2.1 normal
    obtain ⟨pos, down, up⟩ := half_unit (x := edge a i (j + 1) - edge a i j) q (by omega)
    refine ⟨by omega, fun _ => ?_, by intro bad; omega⟩
    rw [← and_assoc]
    refine ⟨?_, ?_⟩
    · have full : 0 < edge a i j → edge a i (j + 1) < a.src →
          edge a i (j + 1) - edge a i j = a.dst := by
        rw [left, right]
        (repeat' split) <;> omega
      rw [Int.add_mul]
      rw [Int.sub_mul] at down up
      by_cases middle : 0 < edge a i j ∧ edge a i (j + 1) < a.src
      · have e := full middle.1 middle.2
        rw [e, whole_sample q]
        have same := congrArg (· * a.whole) e
        rw [Int.sub_mul, Int.mul_comm a.dst a.whole] at same
        have over := middle.1
        have under := middle.2
        have tx : tolerance a (edge a i j) = a.dst := by unfold tolerance; (repeat' split) <;> omega
        have ty : tolerance a (edge a i (j + 1)) = a.dst := by unfold tolerance; (repeat' split) <;> omega
        rw [tx] at below above
        rw [ty]
        omega
      · have extra : tolerance a (edge a i j) + a.dst ≤ tolerance a (edge a i (j + 1)) := by
          unfold tolerance
          (repeat' split) <;> omega
        omega
    · intro tight
      have equal := exact_share q tight i j
      rw [Int.sub_mul] at equal
      rw [Int.add_mul, aligned tight, equal]
      omega
  · have count := points_order q sparse lx (Int.le_of_lt width)
    have p := Int.mul_nonneg (Int.sub_nonneg.mpr count) (Int.le_of_lt q.full)
    have earlier := bal.2.2 sparse
    simp only [contribution, sparse, show (64 : Int) ≠ 0 by decide, ite_false]
    refine ⟨by omega, by intro bad; omega, fun _ => ?_⟩
    rw [earlier, Int.sub_mul]
    omega

private theorem Prefix.balanced (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (sum : Prefix a i j s) :
    (areasWindow a i).start ≤ j ∧ Balanced a (edge a i j) s := by
  induction sum with
  | start =>
    rw [first_edge q first last]
    simp [Balanced, tolerance, points_zero q]
  | next earlier more ih =>
    exact ⟨by omega, ih.2.add q first last ih.1 more⟩

theorem room (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (sum : Prefix a i j s) : 0 ≤ s ∧ s ≤ a.most := by
  have bal := (sum.balanced q first last).2
  obtain ⟨l, r⟩ := bounds q i j
  exact ⟨bal.1, bal.room q l r⟩

private theorem untouched (pos : 0 ≤ x) (small : x ≤ y) : between 0 x y = x := by
  simp only [between, decide_eq_true_eq]
  (repeat' split) <;> omega

private theorem nonnegative (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (left : (areasWindow a i).start ≤ j) (right : j < (areasWindow a i).«end») :
    0 ≤ contribution a i j := by
  obtain ⟨_, _, width⟩ := edges q first last left right
  rcases q.fits with ⟨h, _⟩ | ⟨h, _⟩
  · rw [contribution, ite_eq_left h]
    exact (half_unit q (by omega)).1
  · have count := points_order q h (bounds q i j).1 (Int.le_of_lt width)
    rw [contribution, ite_eq_right (show a.points ≠ 0 by omega)]
    exact Int.mul_nonneg (Int.sub_nonneg.mpr count) (Int.le_of_lt q.full)

/-- At the current row total the C calculation gives the entire rounded
    contribution. This includes full source pixels handled by its fast path. -/
theorem weight (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (sum : Prefix a i j s) (more : j < (areasWindow a i).«end») :
    areasWeight a i j s = contribution a i j := by
  have left := (sum.balanced q first last).1
  have fits := (room q first last (sum.next more)).2
  have pos := nonnegative q first last left more
  have keep := untouched pos (show contribution a i j ≤ a.most - s by omega)
  obtain ⟨x, y, width⟩ := edges q first last left more
  let start := j * a.dst - i * a.src
  let lo := if 0 < start then start else 0
  let hi := if start + a.dst < a.src then start + a.dst else a.src
  change edge a i j = lo at x
  change edge a i (j + 1) = hi at y
  have step : lo < hi := by rw [← x, ← y]; exact width
  simp only [areasWeight, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne]
  split
  · rename_i h
    have plain : a.points = 0 := by
      rcases q.fits with normal | sparse
      · exact normal.1
      have bad := h.1.1
      simp [sparse.1] at bad
    have span : edge a i (j + 1) - edge a i j = a.dst := by
      rw [x, y]
      unfold lo hi start
      (repeat' split) <;> omega
    rw [contribution, ite_eq_left plain, span, whole_sample q] at keep ⊢
    exact keep
  · rw [ite_eq_right (show ¬lo ≥ hi by omega)]
    change between 0 (if a.points ≠ 0 then (pointsBefore a hi - pointsBefore a lo) * a.whole
      else ((hi - lo) * a.whole + a.dst.tdiv 2).tdiv a.dst) (a.most - s) = _
    rw [← x, ← y]
    by_cases plain : a.points = 0
    · have area := Int.mul_nonneg (Int.sub_nonneg.mpr (Int.le_of_lt width)) (Int.le_of_lt q.full)
      have d := q.dest
      rw [contribution, ite_eq_left plain] at keep ⊢
      rw [ite_eq_right (show ¬a.points ≠ 0 from fun bad => bad plain), Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt d),
        Int.tdiv_eq_ediv_of_nonneg (by omega)]
      exact keep
    · rw [contribution, ite_eq_right plain] at keep ⊢
      rw [ite_eq_left plain]
      exact keep

/-- The total of a full window differs from the ideal area by at most
    one unit. For the sparse scale it is exactly the weight of 64 points. -/
theorem final (q : Scale a) (first : 0 ≤ i) (last : i < a.dst)
    (sum : Prefix a i (areasWindow a i).«end» s) :
    (a.points = 0 → -a.dst ≤ s * a.dst - a.src * a.whole ∧
      s * a.dst - a.src * a.whole ≤ a.dst) ∧
    (a.points = 64 → s = 64 * a.whole) := by
  have bal := (sum.balanced q first last).2
  rw [last_edge q first last] at bal
  have src := Int.lt_of_lt_of_le q.dest q.size
  constructor
  · intro normal
    obtain ⟨l, r, -⟩ := bal.2.1 normal
    have tol : tolerance a a.src = 2 * a.dst := by unfold tolerance; (repeat' split) <;> omega
    rw [tol] at l r
    omega
  · intro sparse
    obtain ⟨_, high, which⟩ := points q sparse (Int.le_of_lt src) (Int.le_refl a.src)
    have low := which 63 (by decide)
    rw [bal.2.2 sparse, show pointsBefore a a.src = 64 by omega]

theorem Scale.limit (q : Scale a) : a.whole ≤ a.most := by
  rcases q.fits with ⟨_, h⟩ | ⟨_, h⟩
  · have d := q.dest
    have le := Int.mul_le_mul_of_nonneg_right q.size (Int.le_of_lt q.full)
    rw [Int.mul_comm a.dst] at le
    by_cases small : a.whole ≤ a.most
    · exact small
    have gt := Int.mul_le_mul_of_nonneg_right (show a.most + 1 ≤ a.whole by omega) (Int.le_of_lt d)
    rw [Int.add_mul, Int.one_mul] at gt
    omega
  · have := q.full
    omega

theorem Scale.mode (q : Scale a) : a.points = 0 ∨ a.points = 64 := by
  rcases q.fits with p | p
  · exact .inl p.1
  · exact .inr p.1

open Followed.NextTotal

/-- The accumulator of next_total follows the actual window and adds all
    its shares once, including zero contributions. -/
theorem complete (t : NextTotal.State) (fuel : Nat) (q : Scale t.f.y)
    (first : 0 ≤ t.f.done) (last : t.f.done < t.f.y.dst)
    (enough : let rows := areasWindow t.f.y t.f.done
              (rows.«end» - rows.start).toNat ≤ fuel) :
    Prefix t.f.y t.f.done (areasWindow t.f.y t.f.done).«end» (run fuel t).result := by
  let rows := areasWindow t.f.y t.f.done
  let start := { t with rows := rows, sum := 0, i := rows.start }
  obtain ⟨j, low, high, _⟩ := positive_row q.dest q.size q.full
    q.limit q.mode first last
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.f = t.f ∧ s.rows = rows ∧ s.i ≤ rows.«end» ∧ Prefix t.f.y t.f.done s.i s.sum)
    (fun s => (rows.«end» - s.i).toNat) (by
      rintro s ⟨same, here, le, before⟩ go
      simp only [more1, decide_eq_true_eq, here] at go
      simp only [step1, same]
      rw [weight q first last before go]
      exact ⟨⟨True.intro, here, by omega, before.next go⟩, by omega⟩)
    fuel start ⟨rfl, rfl, show rows.start ≤ rows.«end» by unfold rows; omega, .start⟩ enough
  obtain ⟨⟨_, here, le, made⟩, stop⟩ := all
  simp only [more1, here, decide_eq_false_iff_not] at stop
  have done : (loop fuel more1 (step1 fuel) start).i = rows.«end» := by omega
  rw [done] at made
  exact made

/-- info: 'Kotsubu.Spec.Areas.Shares.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Areas.Shares
