import Spec.JpegEdge

/-! # From the error of the actual samples to the whole picture

The mean and detail tests use a witness beyond the edge. The third test
adds up errors only at visible places, separately for each plane. A
sufficient budget here uses just the squares of the free half steps and
the squared allowance. It leaves the cross term of the definition unused.
It need not hold for every image accepted by the writer. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares Loss

variable {p : Loss.Plane} {x y quality : Nat} {v e : Nat → Rat}

def visibleSquares (p : Loss.Plane) (x y : Nat) (a : Nat → Rat) : Rat :=
  total ((visible p x y).toList.map fun i => a i ^ 2)

def roundingSquares (quality : Nat) (color : Bool) (v : Nat → Rat) : Rat :=
  total ((List.range 64).map fun k => freePart quality color (samplesOf v) k ^ 2)

def Budget (p : Loss.Plane) (quality x y : Nat) (v e : Nat → Rat) : Prop :=
  visibleSquares p x y e ≤ roundingSquares quality p.color v +
    allowance quality ^ 2 * visibleSquares p x y (opacity p x y)

private theorem sum_visible (a : Nat → Rat) :
    Loss.sum ((visible p x y).map fun i => (samplesOf a)[i]! ^ 2) = visibleSquares p x y a := by
  unfold Loss.sum visibleSquares
  rw [← Array.foldl_toList, Array.toList_map]
  apply congrArg total
  apply List.map_congr_left
  intro i hi
  have h : i < 64 ∧ inside p x y i := by simpa [visible] using hi
  rw [at_sample _ h.1]

/-- The cost on the visible samples, even for a different choice of
    the errors outside the picture. -/
theorem Reads.visible_cost (r : Reads p x y v e) (behind : Array Rat) :
    (p.square quality x y behind).lost = visibleSquares p x y e := by
  let seen := samplesOf (opacity p x y)
  let err := fun i => if inside p x y i then
    seen[i]! * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8))
    else behind.getD i 0
  change Loss.sum ((visible p x y).map fun i => (samplesOf err)[i]! ^ 2) +
    Loss.sum ((visible p x y).map fun i => p.uneven.at (x + i % 8) (y + i / 8)) = _
  rw [r.no_other, Rat.add_zero, sum_visible]
  unfold visibleSquares
  apply congrArg total
  apply List.map_congr_left
  intro i hi
  have h : i < 64 ∧ inside p x y i := by simpa [visible] using hi
  dsimp only [err, seen]
  simp only [h.2, ↓reduceIte, at_sample _ h.1, r.shown i h.1 h.2]

theorem Reads.visible_credit (r : Reads p x y v e) (behind : Array Rat) :
    let a := allowance quality
    let n := visibleSquares p x y (opacity p x y)
    let t := roundingSquares quality p.color v
    (p.square quality x y behind).allowed = t + 2 * a * root (t * n) + a ^ 2 * n := by
  let seen := samplesOf (opacity p x y)
  have want : samplesOf (fun i => seen[i]! * (p.want.nearest (x + i % 8) (y + i / 8) - 128)) = samplesOf v := by
    apply same_samples
    intro i hi
    dsimp only [seen]
    rw [at_sample _ hi]
    exact r.source i hi
  let source := samplesOf (fun i => seen[i]! * (p.want.nearest (x + i % 8) (y + i / 8) - 128))
  let n := Loss.sum ((visible p x y).map fun i => seen[i]! ^ 2)
  let t := Loss.sum ((samplesOf (freePart quality p.color source)).map (· ^ 2))
  have count : n = visibleSquares p x y (opacity p x y) := sum_visible _
  have credit : t = roundingSquares quality p.color v := by
    dsimp only [t, source]
    rw [want]
    unfold samplesOf Loss.sum roundingSquares total
    rw [← Array.foldl_toList, Array.toList_map, Array.toList_map, Array.toList_range, List.map_map]
    rfl
  change t + 2 * allowance quality * root (t * n) + allowance quality ^ 2 * n = _
  rw [credit, count]

private theorem root_nonnegative (x : Rat) : 0 ≤ root x := by
  unfold root
  rw [← Rat.num_nonneg, Rat.num_mkRat]
  split
  · exact Int.le_refl _
  · exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem Reads.within_budget (r : Reads p x y v e) (budget : Budget p quality x y v e)
    (behind : Array Rat) :
    (p.square quality x y behind).lost ≤ (p.square quality x y behind).allowed := by
  rw [r.visible_cost, r.visible_credit]
  have a : 0 ≤ 2 * allowance quality := by unfold allowance; grind
  have extra := Rat.mul_nonneg a (root_nonnegative
    (roundingSquares quality p.color v * visibleSquares p x y (opacity p x y)))
  unfold Budget at budget
  grind

private theorem totals (results : List (Nat × Verdict))
    (h : ∀ item ∈ results, Passes item.2 ∧ item.2.lost ≤ item.2.allowed) :
    (results.all (fun item => item.2.mean && item.2.detail) &&
      (List.range 3).all fun i =>
        let one := results.filter (·.1 = i)
        total (one.map (·.2.lost)) ≤ total (one.map (·.2.allowed))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro v hv
    rw [Bool.and_eq_true]
    exact (h v hv).1
  · intro i _
    apply decide_eq_true
    apply total_le
    intro v hv
    exact (h v (List.mem_filter.mp hv).1).2

private theorem chosen (modes : List Way) (planes : Way → List Loss.Plane) (way : Way) {i : Nat}
    (hp : (p, i) ∈ (((modes.map fun mode => (mode, planes mode)).lookup way).getD []).zipIdx) :
    ∃ mode, (p, i) ∈ (planes mode).zipIdx ∧ mode = way := by
  induction modes with
  | nil => simp at hp
  | cons m modes ih =>
    simp only [List.map_cons, List.lookup] at hp
    split at hp
    · rename_i same
      exact ⟨m, hp, (beq_iff_eq.mp same).symm⟩
    · exact ih hp

/-- Only the way selected for the current part matters. For a shared
    plane there is just one square in the part. -/
def AtSquares (w h : Nat) (planes : Way → List Loss.Plane) (ways : Grid Way)
    (check : Loss.Plane → Nat → Nat → Nat → Prop) : Prop :=
  let across := (w + 15) / 16
  ∀ part, part < across * ((h + 15) / 16) →
    let column := part % across
    let row := part / across
    ∀ p i, (p, i) ∈ (planes (ways.at column row)).zipIdx →
      let side := if p.want.w = w && p.want.h = h then 2 else 1
      ∀ k, k < side * side →
        let x := 8 * (side * column + k % side)
        let y := 8 * (side * row + k / side)
        x < p.want.w → y < p.want.h → check p i x y

-- A mismatch of positions is a failed check before expanding all 64 waves.
attribute [local irreducible] Loss.Plane.square

theorem holds_at {w h : Nat} {planes : Way → List Loss.Plane} {choice : Choice}
    (check : AtSquares w h planes choice.ways fun p i x y =>
      Passes (p.square quality x y (choice.behind i x y)) ∧
      ∃ v e, Reads p x y v e ∧ Budget p quality x y v e) :
    holds w h quality planes choice = true := by
  unfold holds
  apply totals
  intro item member
  obtain ⟨part, which, sub⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨plane, i⟩, hp, rest⟩ := List.mem_flatMap.mp sub
  obtain ⟨way, picked, eq⟩ := chosen _ _ _ hp
  rw [eq] at picked
  obtain ⟨k, place, atPlace⟩ := List.mem_filterMap.mp rest
  have bound := check part (List.mem_range.mp which) plane i picked k (List.mem_range.mp place)
  dsimp only at atPlace bound
  generalize (if plane.want.w = w && plane.want.h = h then 2 else 1) = side at atPlace bound
  split at atPlace
  · rename_i here
    simp only [Bool.and_eq_true, decide_eq_true_eq] at here
    obtain ⟨passes, src, err, reads, cost⟩ := bound here.1 here.2
    cases Option.some.inj atPlace
    exact ⟨passes, reads.within_budget cost _⟩
  · contradiction

/-- Use the actual part selection and positions of Loss.holds. No
    conditions on a nonexistent square to the right or below an edge. -/
theorem picture_holds {w h : Nat} {planes : Way → List Loss.Plane} {choice : Choice}
    (check : ∀ way p i, (p, i) ∈ (planes way).zipIdx → ∀ bx byRow,
      8 * bx < p.want.w → 8 * byRow < p.want.h →
      let x := 8 * bx
      let y := 8 * byRow
      Passes (p.square quality x y (choice.behind i x y)) ∧
      ∃ v e, Reads p x y v e ∧ Budget p quality x y v e) :
    holds w h quality planes choice = true := by
  apply holds_at
  intro part _ column row p i member side k _ x y width height
  exact check _ p i member _ _ width height

/-- A version that needs no verdicts. The numerical bounds concern the
    visible residual around a freely rounded field. Every plane can use
    its own field, even when the chroma grid differs from the luma grid. -/
theorem from_residuals {w h : Nat} {planes : Way → List Loss.Plane} {choice : Choice}
    (check : ∀ way p i, (p, i) ∈ (planes way).zipIdx → ∀ bx byRow,
      8 * bx < p.want.w → 8 * byRow < p.want.h →
      let x := 8 * bx
      let y := 8 * byRow
      ∃ v e q, Reads p x y v e ∧ Free quality p.color v q ∧
        choice.behind i x y = samplesOf (fillCut p x y e q) ∧
        along 64 (residual p x y e q) (residual p x y e q) ≤
          (visible p x y).size * allowance quality ^ 2 ∧
        Budget p quality x y v e) :
    holds w h quality planes choice = true := by
  apply picture_holds
  intro way plane i member bx byRow width height
  obtain ⟨src, err, q, reads, free, outside, small, cost⟩ := check way plane i member bx byRow width height
  dsimp only
  rw [outside]
  exact ⟨reads.cut_small free small, src, err, reads, cost⟩

/-- info: 'Kotsubu.Spec.JpegWritten.from_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms from_residuals

end Kotsubu.Spec.JpegWritten
