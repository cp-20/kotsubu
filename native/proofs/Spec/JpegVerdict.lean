import Spec.JpegSquaresRight
import Spec.Loss

/-! # What the JPEG error test says about the square in the definition

The writer works in the coordinates of an orthogonal basis. The definition takes
dot products with its patterns. With rational cosines their squared lengths
differ slightly from one. Keep this difference even at the rounding threshold. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares Loss

private theorem row_upper : ∀ u ∈ List.range 8, row u ≤ 1.0000004 := by
  unfold row
  decide +kernel

theorem squares_upper {k : Nat} (hk : k < 64) : squares k ≤ 1.000001 := by
  have first : k % 8 ∈ List.range 8 := List.mem_range.mpr (by omega)
  have last : k / 8 ∈ List.range 8 := List.mem_range.mpr (by omega)
  have := (row_near _ last).1
  have := Rat.mul_le_mul_of_nonneg_right (row_upper _ first) (show 0 ≤ row (k / 8) by grind)
  have := row_upper _ last
  rw [squares_rows hk]
  grind

theorem half_limits (quality : Nat) (color : Bool) {k : Nat} (hk : k < 64) :
    0 ≤ halfStep quality color k ∧ halfStep quality color k ≤ 128 := by
  unfold halfStep
  rw [standardAt_eq quality color k hk]
  unfold standardAt
  grind

/-- A half step stays fixed even as the strength and the error change units. -/
theorem rescale_excess {t h : Rat} (a : Rat) (b : Rat) (pos : 0 ≤ t) (small : t ≤ 1.000001)
    (limit : 0 ≤ h ∧ h ≤ 128) :
    beyond h (t * a) (t * b) ≤ 1.000001 * beyond h a b + 0.000128 := by
  have left := Rat.mul_le_mul_of_nonneg_left (show min (size a) h ≤ size a by grind) pos
  have right := Rat.mul_le_mul_of_nonneg_left (show min (size a) h ≤ h by grind) pos
  have bound := Rat.mul_le_mul_of_nonneg_right small limit.1
  have kept : t * min (size a) h ≤ min (t * size a) h + 0.000128 := by grind
  have off := Rat.mul_le_mul_of_nonneg_left (show size b - min (size a) h ≤ beyond h a b by unfold beyond; grind) pos
  have more := Rat.mul_le_mul_of_nonneg_right small (show 0 ≤ beyond h a b by unfold beyond; grind)
  rw [beyond, size_times, size_times, show size t = t by unfold size; grind]
  have : 0 ≤ beyond h a b := by unfold beyond; grind
  grind

private theorem within_scale {c most : Rat} {f : Nat → Rat} (h : Within (List.range 64) f most) :
    Within (List.range 64) (fun k => c * f k) (c * most) := by
  unfold Within at *
  simp only [show ∀ t : Rat, (c * t) ^ 2 = c ^ 2 * t ^ 2 by intro t; grind]
  rw [total_mul]
  have := Rat.mul_le_mul_of_nonneg_left h (square_positive c)
  grind

/-- A loss expressed in precisely the units of `Loss.wavesOf`. -/
def charged (quality : Nat) (color : Bool) (want error : Nat → Rat) (k : Nat) : Rat :=
  beyond (halfStep quality color k) (along 64 want (pattern k)) (along 64 error (pattern k))

theorem dot_wave (v : Nat → Rat) {k : Nat} (hk : k < 64) :
    along 64 v (pattern k) = squares k * waveOf v k := by
  have := squares_near hk
  unfold waveOf
  grind

theorem charged_within (s : Square) {quality : Nat} {color : Bool}
    (keeps : Within (List.range 64) (s.loses (halfStep quality color)) (7 / 4 * allowance quality - 1 / 1000)) :
    Within (List.range 64) (charged quality color s.source (fun i => s.shown i - s.source i))
      (7 / 4 * allowance quality) := by
  have a : 3 / 2 ≤ allowance quality ∧ allowance quality ≤ 11 := by unfold allowance; grind
  have b : Within (List.range 64) (fun _ => 0.000128) 0.000128 := by
    unfold Within
    rw [total_same]
    exact Rat.le_refl
  have large := Within.add (by grind) (by decide +kernel) (within_scale (c := 1.000001) keeps) b
  refine Within.less (large.more (by grind) (by grind)) fun k hk => ?_
  have inside := List.mem_range.mp hk
  have := squares_near inside
  constructor
  · unfold charged beyond
    grind
  · unfold charged
    rw [dot_wave _ inside, dot_wave _ inside, waveOf_minus]
    exact rescale_excess _ _ (by grind) (squares_upper inside) (half_limits quality color inside)


/-- Coordinates in the order in which the verdict visits the square. -/
def samplesOf (v : Nat → Rat) : Array Rat := (Array.range 64).map v

theorem at_sample (v : Nat → Rat) {i : Nat} (hi : i < 64) : (samplesOf v)[i]! = v i := by
  simp [samplesOf, hi]

theorem sample_sum (v : Nat → Rat) :
    Loss.sum (samplesOf v) = total ((List.range 64).map v) := by
  unfold Loss.sum samplesOf total
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_range]

theorem same_samples {v w : Nat → Rat} (same : ∀ i, i < 64 → v i = w i) : samplesOf v = samplesOf w := by
  apply Array.ext
  · simp [samplesOf]
  · intro i hi _
    simp only [samplesOf, Array.size_map, Array.size_range] at hi
    simp [samplesOf, same i hi]

theorem measured_wave (v : Nat → Rat) {k : Nat} (hk : k < 64) :
    (wavesOf (samplesOf v))[k]! = along 64 v (pattern k) := by
  have size : cosines.size = 64 := by simp [cosines]
  have row : cosines[k]!.size = 64 := by simp [cosines, hk]
  have get : (wavesOf (samplesOf v))[k]! = Loss.sum (cosines[k]!.zipWith (· * ·) (samplesOf v)) := by
    unfold wavesOf
    rw [getElem!_pos _ _ (by simp [size, hk]), Array.getElem_map, getElem!_pos cosines k (by omega)]
  rw [get, along_comm]
  unfold Loss.sum
  rw [← Array.foldl_toList]
  change dot cosines[k]! (samplesOf v) = _
  rw [dot_along row (by simp [samplesOf])]
  refine congrArg total (List.map_congr_left fun i hi => ?_)
  change pattern k i * (samplesOf v)[i]! = _
  rw [at_sample v (List.mem_range.mp hi)]

theorem distance_size (a : Rat) : distance a 0 = size a := by unfold distance size; grind

/-- The free part of a wave's change. The mean gets none of it. -/
def freePart (quality : Nat) (color : Bool) (source : Array Rat) (k : Nat) : Rat :=
  if k = 0 then 0 else min (distance (wavesOf source)[k]! 0) ((standardSteps quality color)[k]! / 2)

theorem free_part (quality : Nat) (color : Bool) (v : Nat → Rat) {k : Nat} (hk : k < 64) :
    freePart quality color (samplesOf v) k = min (size (along 64 v (pattern k))) (halfStep quality color k) := by
  unfold freePart halfStep
  rw [measured_wave _ hk, distance_size]
  split
  · unfold size
    grind
  · rfl

theorem actual_loss (quality : Nat) (color : Bool) (v e : Nat → Rat) :
    Loss.sum ((wavesOf (samplesOf e)).zipWith (fun d l => max 0 (distance d 0 - l) ^ 2)
      (samplesOf (freePart quality color (samplesOf v)))) =
    total ((List.range 64).map fun k => charged quality color v e k ^ 2) := by
  rw [← sample_sum]
  apply congrArg Loss.sum
  apply Array.ext
  · simp [wavesOf, cosines, samplesOf]
  · intro i hi hj
    have h : i < 64 := by simpa [samplesOf] using hj
    have h1 : i < (wavesOf (samplesOf e)).size := by simp [wavesOf, cosines, h]
    have h2 : i < (samplesOf (freePart quality color (samplesOf v))).size := by simp [samplesOf, h]
    rw [Array.getElem_zipWith, ← getElem!_pos (wavesOf (samplesOf e)) i h1,
      ← getElem!_pos (samplesOf (freePart quality color (samplesOf v))) i h2,
      ← getElem!_pos (samplesOf (fun k => charged quality color v e k ^ 2)) i hj]
    rw [measured_wave _ h, at_sample _ h, free_part _ _ _ h, distance_size, at_sample _ h]
    rfl

/-- The same last row and column as in `Plane.square`. Opacity is part of
    both the reference and the error. A hidden value needs no decoded pixel. -/
def inside (p : Loss.Plane) (x y i : Nat) : Bool :=
  x + i % 8 < p.want.w && y + i / 8 < p.want.h

def visible (p : Loss.Plane) (x y : Nat) := (Array.range 64).filter (inside p x y)

def opacity (p : Loss.Plane) (x y i : Nat) : Rat := p.seen.nearest (x + i % 8) (y + i / 8)

structure Reads (p : Loss.Plane) (x y : Nat) (want error : Nat → Rat) : Prop where
  source : ∀ i, i < 64 → opacity p x y i * (p.want.nearest (x + i % 8) (y + i / 8) - 128) = want i
  shown : ∀ i, i < 64 → inside p x y i →
    opacity p x y i * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8)) = error i
  even : ∀ i, i < 64 → inside p x y i → p.uneven.at (x + i % 8) (y + i / 8) = 0

/-- The two limits that the definition checks separately for each square. -/
def FitsDetail (a m lost : Rat) : Prop :=
  let k := 7 / 4 * a - 1
  let more := lost - 64 - k ^ 2 * m
  more ≤ 0 ∨ more ^ 2 ≤ 256 * k ^ 2 * m

def Passes (v : Verdict) : Prop := v.mean = true ∧ v.detail = true

theorem Reads.no_other {p : Loss.Plane} {x y : Nat} {v e : Nat → Rat} (r : Reads p x y v e) :
    Loss.sum ((visible p x y).map fun i => p.uneven.at (x + i % 8) (y + i / 8)) = 0 := by
  unfold Loss.sum
  rw [← Array.foldl_toList, Array.toList_map]
  change total _ = 0
  refine (congrArg total (List.map_congr_left ?_)).trans (total_zero _)
  intro i hi
  have h : i < 64 ∧ inside p x y i := by simpa [visible] using hi
  exact r.even i h.1 h.2

/-- Passing the actual verdict, with a concrete choice behind the cut. -/
theorem Reads.passes {p : Loss.Plane} {x y quality : Nat} {v e : Nat → Rat} (r : Reads p x y v e)
    (mean : distance (total ((List.range 64).map e)) 0 ≤ 64 * allowance quality)
    (detail : FitsDetail (allowance quality) (visible p x y).size
      (total ((List.range 64).map fun k => charged quality p.color v e k ^ 2))) :
    Passes (p.square quality x y (samplesOf e)) := by
  let seen := samplesOf (opacity p x y)
  have want : samplesOf (fun i => seen[i]! * (p.want.nearest (x + i % 8) (y + i / 8) - 128)) = samplesOf v := by
    apply same_samples
    intro i hi
    dsimp only [seen]
    rw [at_sample _ hi]
    exact r.source i hi
  have errors : samplesOf (fun i => if inside p x y i then
      seen[i]! * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8))
      else (samplesOf e).getD i 0) = samplesOf e := by
    apply same_samples
    intro i hi
    split
    · rename_i here
      dsimp only [seen]
      rw [at_sample _ hi]
      exact r.shown i hi here
    · simp [samplesOf, Array.getD_eq_getD_getElem?, hi]
  unfold Passes Loss.Plane.square samplesOf
  dsimp only
  unfold seen samplesOf opacity at want errors
  unfold inside at errors
  have flat := r.no_other
  unfold visible inside at flat
  rw [want, errors, flat, Rat.add_zero]
  change decide (distance (Loss.sum (samplesOf e)) 0 ≤ 64 * allowance quality) = true ∧ _
  rw [sample_sum]
  refine ⟨decide_eq_true mean, ?_⟩
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  unfold FitsDetail at detail
  have loss := actual_loss quality p.color v e
  unfold samplesOf freePart at loss
  rw [loss]
  exact detail

theorem enough_whole {a lost : Rat} (bound : lost ≤ 64 * (7 / 4 * a) ^ 2) :
    FitsDetail a 64 lost := by
  let k := 7 / 4 * a - 1
  have small : lost - 64 - k ^ 2 * 64 ≤ 128 * k := by unfold k; grind
  rcases (Rat.le_total : lost - 64 - k ^ 2 * 64 ≤ 0 ∨ 0 ≤ lost - 64 - k ^ 2 * 64) with h | h
  · exact .inl h
  · exact .inr (Rat.le_trans (squared_le h small) (by grind))

theorem visible_full {p : Loss.Plane} {x y : Nat} (width : x + 8 ≤ p.want.w) (height : y + 8 ≤ p.want.h) :
    (visible p x y).size = 64 := by
  have all : (visible p x y) = Array.range 64 := by
    apply Array.filter_eq_self.mpr
    intro i hi
    have h : i < 64 := by simpa using hi
    simp only [inside, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [all, Array.size_range]

/-- Moving black below zero and white above 255 is exactly the choice allowed for JPEG. -/
theorem means_sample {file shown : Rat} (h : clip shown = clip file) :
    meant true (clip file + 128) (shown + 128) = true := by
  unfold meant
  rw [← h]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold clip
  grind

/-- The same witness works at every visible place and in the error test. -/
theorem Right.whole {quality : Nat} {color : Bool} {v : Nat → Rat} {decoded : Nat → Int}
    (right : Right quality color v decoded) :
    ∃ shown : Nat → Rat, (∀ i, i < 64 → meant true (clip (decoded i) + 128) (shown i + 128) = true) ∧
      ∀ (p : Loss.Plane) (x y : Nat), p.color = color → x + 8 ≤ p.want.w → y + 8 ≤ p.want.h →
        Reads p x y v (fun i => shown i - v i) →
        Passes (p.square quality x y (samplesOf (fun i => shown i - v i))) := by
  obtain ⟨s, rfl, same, bound, mean⟩ := right
  refine ⟨s.shown, fun i hi => means_sample (same i hi), ?_⟩
  intro p x y plane width height reads
  refine reads.passes mean ?_
  rw [visible_full width height, plane, show ((64 : Nat) : Rat) = 64 from rfl]
  apply enough_whole
  exact charged_within s bound

/-! ## Squares at the edge of the picture

Choose a field `q` whose waves fit the free part. On the visible pixels keep
the actual error. Elsewhere use `q` itself. The squared distance from `q`
then only counts visible pixels. This construction includes `q = 0`. -/

def Free (quality : Nat) (color : Bool) (source q : Nat → Rat) : Prop :=
  ∀ k, k < 64 → size (along 64 q (pattern k)) ≤ freePart quality color (samplesOf source) k

def fillCut (p : Loss.Plane) (x y : Nat) (e q : Nat → Rat) (i : Nat) : Rat :=
  if inside p x y i then e i else q i

def residual (p : Loss.Plane) (x y : Nat) (e q : Nat → Rat) (i : Nat) : Rat :=
  if inside p x y i then e i - q i else 0

theorem residual_eq (p : Loss.Plane) (x y : Nat) (e q : Nat → Rat) :
    residual p x y e q = (fun i => fillCut p x y e q i - q i) := by
  funext i
  unfold fillCut residual
  split <;> grind

theorem dots_squared (r : Nat → Rat) :
    total ((List.range 64).map fun k => along 64 r (pattern k) ^ 2) ≤ 1.000001 * along 64 r r := by
  rw [parseval basis.complete basis.some r, ← total_mul]
  apply total_le
  intro k hk
  have inside := List.mem_range.mp hk
  have lo := squares_near inside
  have hi := squares_upper inside
  change _ ≤ 1.000001 * (waveOf r k ^ 2 * squares k)
  rw [dot_wave r inside]
  have := Rat.mul_le_mul_of_nonneg_right hi
    (Rat.mul_nonneg (square_positive (waveOf r k)) (show 0 ≤ squares k by grind))
  grind

theorem Free.zero_mean {quality : Nat} {color : Bool} {v q : Nat → Rat} (free : Free quality color v q) :
    total ((List.range 64).map q) = 0 := by
  have h := free 0 (by decide)
  simp only [freePart, ↓reduceIte, size_le] at h
  have eq : along 64 q (pattern 0) = flat * total ((List.range 64).map q) := by
    rw [along_comm, ← total_mul]
    refine congrArg total (List.map_congr_left fun i hi => ?_)
    rw [pattern_flat (List.mem_range.mp hi)]
  rw [eq] at h
  have := flat_near.1
  grind

theorem Free.pays {quality : Nat} {color : Bool} {v q : Nat → Rat}
    (free : Free quality color v q) (e : Nat → Rat) :
    total ((List.range 64).map fun k => charged quality color v e k ^ 2) ≤
    1.000001 * along 64 (fun i => e i - q i) (fun i => e i - q i) := by
  refine Rat.le_trans (total_le _ _ _ ?_) (dots_squared _)
  intro k hk
  have inside := List.mem_range.mp hk
  have h := free k inside
  rw [free_part _ _ _ inside] at h
  rw [← size_squared (along _ _ _)]
  unfold charged beyond
  apply squared_le (by grind)
  rw [along_minus]
  unfold size at *
  grind

theorem FitsDetail.less {a m cost bound : Rat} (h : FitsDetail a m bound) (le : cost ≤ bound) :
    FitsDetail a m cost := by
  unfold FitsDetail at *
  dsimp only at *
  by_cases ok : cost - 64 - (7 / 4 * a - 1) ^ 2 * m ≤ 0
  · exact .inl ok
  · exact .inr (Rat.le_trans (squared_le (by grind)
      (show cost - 64 - (7 / 4 * a - 1) ^ 2 * m ≤ bound - 64 - (7 / 4 * a - 1) ^ 2 * m by grind)) (by grind))

theorem Reads.cut {p : Loss.Plane} {x y quality : Nat} {v e q : Nat → Rat} (r : Reads p x y v e)
    (free : Free quality p.color v q)
    (mean : distance (total ((List.range 64).map (residual p x y e q))) 0 ≤ 64 * allowance quality)
    (detail : FitsDetail (allowance quality) (visible p x y).size
      (1.000001 * along 64 (residual p x y e q) (residual p x y e q))) :
    Passes (p.square quality x y (samplesOf (fillCut p x y e q))) := by
  have use : Reads p x y v (fillCut p x y e q) := by
    refine ⟨r.source, ?_, r.even⟩
    intro i hi here
    simp only [r.shown i hi here, fillCut, here, ite_true]
  refine use.passes ?_ ?_
  · have eq : fillCut p x y e q = (fun i => residual p x y e q i + q i) := by
      rw [residual_eq]
      funext i
      grind
    rw [eq, total_add, free.zero_mean, Rat.add_zero]
    exact mean
  · rw [residual_eq] at detail
    exact detail.less (free.pays _)

/-- A bound from the visible error energy alone. This avoids computing a square root. -/
theorem energy_mean {a : Rat} {r : Nat → Rat} (pos : 0 < a)
    (energy : along 64 r r ≤ 64 * a ^ 2) :
    distance (total ((List.range 64).map r)) 0 ≤ 64 * a := by
  have one (t : Rat) (same : t ^ 2 = a ^ 2) :
      2 * t * total ((List.range 64).map r) ≤ 128 * a ^ 2 := by
    have h := total_le (List.range 64) (fun i => 2 * t * r i)
      (fun i => r i * r i + a ^ 2) fun i _ => by
        have := square_positive (r i - t)
        grind
    rw [total_mul, total_add, total_same, show ((64 : Nat) : Rat) = 64 from rfl] at h
    unfold along at energy
    grind
  have high := one a rfl
  have low := one (-a) (by grind)
  rw [distance_size, size_le]
  constructor <;> refine Rat.le_of_mul_le_mul_right ?_ pos <;> grind

theorem enough_cut {a m cost : Rat} (positive : 3 / 2 ≤ a) (count : 0 ≤ m) (bound : cost ≤ m * a ^ 2) :
    FitsDetail a m (1.000001 * cost) := by
  have k : 1.01 * a ≤ 7 / 4 * a - 1 := by grind
  have room := Rat.mul_le_mul_of_nonneg_right (squared_le (by grind) k) count
  have nonneg := Rat.mul_nonneg count (square_positive a)
  exact .inl (by grind)

theorem visible_size (p : Loss.Plane) (x y : Nat) : (visible p x y).size ≤ 64 := by
  unfold visible
  apply Nat.le_trans Array.size_filter_le
  simp

/-- A sufficient check on the visible samples even at a corner. It takes
    the mean and the detail from a single quadratic bound. -/
theorem Reads.cut_small {p : Loss.Plane} {x y quality : Nat} {v e q : Nat → Rat} (r : Reads p x y v e)
    (free : Free quality p.color v q)
    (bound : along 64 (residual p x y e q) (residual p x y e q) ≤ (visible p x y).size * allowance quality ^ 2) :
    Passes (p.square quality x y (samplesOf (fillCut p x y e q))) := by
  have a : 3 / 2 ≤ allowance quality := by unfold allowance; grind
  have m : 0 ≤ ((visible p x y).size : Rat) := by exact_mod_cast Nat.zero_le _
  have n : ((visible p x y).size : Rat) ≤ 64 := by exact_mod_cast visible_size p x y
  exact r.cut free (energy_mean (by grind)
    (Rat.le_trans bound (Rat.mul_le_mul_of_nonneg_right n (square_positive _)))) (enough_cut a m bound)

/-- Zero is always an available choice, including for a square with a flat reference. -/
theorem free_zero (quality : Nat) (color : Bool) (v : Nat → Rat) : Free quality color v (fun _ => 0) := by
  intro k hk
  have zero : along 64 (fun _ => 0) (pattern k) = 0 := by
    unfold along
    simp only [Rat.zero_mul, total_zero]
  have h := (half_limits quality color hk).1
  rw [zero, free_part _ _ _ hk]
  unfold size
  grind

end Kotsubu.Spec.JpegWritten
