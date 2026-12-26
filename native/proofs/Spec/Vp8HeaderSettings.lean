import Spec.Vp8Segments

/-! # Filter thresholds and quantization steps in the VP8 frame header

The C tables are indexed by segment. A row of the filter table has
one entry for each size of brightness prediction. A row of the step
table has one entry for each kind of coefficient block. -/

namespace Kotsubu.Spec.Vp8.Places
namespace HeaderSettings

variable {data : File}

/-- The segment adjustment precedes the two filter deltas. Level zero in
    the frame disables the filter even if the adjustments are positive. -/
def strength (s : Segmentation) (level : Nat) (d : FilterDeltas) (i : Nat) (small : Bool) : Nat :=
  let base := clamped (s.filterLevel[i]! + if s.absolute then 0 else (level : Int)) 63
  clamped ((base : Int) + d.refFrame + if small then d.mode else 0) (if level = 0 then 0 else 63)

theorem strength_eq (h : Header) (i : Nat) (small : Bool) :
    strength h.segmentation h.filterLevel h.deltas i small = h.filterLevelOf i small := by
  simp only [strength, clamped, Header.filterLevelOf]
  split <;> split <;> split <;> omega

theorem smoothing_eq (level sharpness : Nat) (simple : Bool) :
    smoothing level sharpness simple =
      (let t := thresholds level sharpness
       ⟨t.mbedgeLimit, t.subBedgeLimit, if simple then 255 else t.interiorLimit,
        if simple then 0 else t.hevThreshold + 1, level⟩) := by
  have interior :
      (let k := if sharpness > 4 then 2 else if sharpness > 0 then 1 else 0
       let v := level >>> k
       let v := if sharpness ≠ 0 && v > 9 - sharpness then 9 - sharpness else v
       if v = 0 then 1 else v) = (thresholds level sharpness).interiorLimit := by
    simp only [thresholds, Nat.shiftRight_eq_div_pow, Bool.and_eq_true, decide_eq_true_eq]
    by_cases zero : sharpness = 0
    · subst sharpness
      simp
      split <;> omega
    · by_cases high : sharpness > 4
      · simp [zero, high]
        split <;> split <;> omega
      · simp [zero, high, show sharpness > 0 by omega]
        split <;> split <;> omega
  have outer : 2 * level + (thresholds level sharpness).interiorLimit + 4 =
      (thresholds level sharpness).mbedgeLimit := by simp only [thresholds]; omega
  have inner : 2 * level + (thresholds level sharpness).interiorLimit =
      (thresholds level sharpness).subBedgeLimit := by simp only [thresholds]; omega
  have rough : (if level ≥ 40 then 3 else if level ≥ 15 then 2 else 1) =
      (thresholds level sharpness).hevThreshold + 1 := by
    simp only [thresholds]
    split
    · rfl
    · split <;> rfl
  dsimp only at interior
  simp only [smoothing, interior, rough]
  rw [outer, inner]

structure Filter where
  simple : Bool
  level : Nat
  sharpness : Nat
  deltas : FilterDeltas

def filters (s : Segmentation) (f : Filter) : Bool × Array (Array Smoothing) :=
  (f.simple, (Array.range 4).map fun i =>
    #[smoothing (strength s f.level f.deltas i false) f.sharpness f.simple,
      smoothing (strength s f.level f.deltas i true) f.sharpness f.simple])

theorem filters_eq (h : Header) :
    filters h.segmentation ⟨h.simpleFilter, h.filterLevel, h.sharpness, h.deltas⟩ =
      (h.simpleFilter, (Array.range 4).map fun i => #[limitsOf h i false, limitsOf h i true]) := by
  simp only [filters, strength_eq, smoothing_eq, limitsOf]


/-- The C array holds the four reference-frame deltas followed by the four
    prediction-mode deltas. The definition reads the groups separately. -/
theorem eight (p : StateM Coder Int) :
    ((Array.range 8).mapM fun _ => p) =
      (do let refs ← (Array.range 4).mapM fun _ => p
          let modes ← (Array.range 4).mapM fun _ => p
          return refs ++ modes) := by
  have nums : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := @List.range_add 4 4
  simp [Array.mapM_eq_mapM_toList, nums, List.mapM_append, List.mapM_map, Function.comp_def]

theorem at_zero (a b : Array Int) (ha : a.size = 4) : (a ++ b)[0]! = a[0]! := by
  rw [getElem!_pos (a ++ b) 0 (by simp [ha]; omega), Array.getElem_append_left (by omega),
    getElem!_pos a 0 (by omega)]

theorem at_four (a b : Array Int) (ha : a.size = 4) (hb : b.size = 4) :
    (a ++ b)[4]! = b[0]! := by
  rw [getElem!_pos (a ++ b) 4 (by simp [ha, hb]), Array.getElem_append_right (by omega),
    ← getElem!_pos, ha]

def readFilter : Reader Filter := do
  let simple ← flag
  let level ← literal 6
  let sharpness ← literal 3
  let deltas ← mbLfAdjustments
  return ⟨simple, level, sharpness, deltas⟩

theorem filter_read (s : Segmentation) :
    Reads data readFilter (readSmoothing data (Segment.store s)) (filters s) (fun _ => True) := by
  unfold readFilter readSmoothing
  apply Reads.fair.bind
  intro simple _
  apply (Reads.bits 6).bind
  intro level _
  apply (Reads.bits 3).bind
  intro sharpness _
  simp only [mbLfAdjustments, optional, bind_assoc]
  apply Reads.fair.bind
  intro enabled _
  cases enabled with
  | false =>
    simp only [given, id_eq, Bool.false_eq_true, ite_false, pure_bind]
    exact Reads.result (by simp [filters, strength, Segment.store]; intro i _; constructor <;> rfl) trivial
  | true =>
    simp only [given, id_eq, ite_true, bind_assoc]
    apply Reads.fair.bind
    intro update _
    cases update with
    | false =>
      simp only [Bool.false_eq_true, ite_false, id_eq, pure_bind]
      exact Reads.result (by simp [filters, strength, Segment.store]; intro i _; constructor <;> rfl) trivial
    | true =>
      simp only [id_eq, ite_true, bind_assoc, pure_bind, eight]
      apply (Reads.repeat_read 4 (Reads.delta 6)).bind
      intro a ha
      apply (Reads.repeat_read 4 (Reads.delta 6)).bind
      intro b hb
      apply Reads.result
      · simp only [id_eq, at_zero a b ha.1, at_four a b ha.1 hb.1]
        simp [filters, strength, Segment.store]
        intro i _
        constructor <;> rfl
      · trivial


/-- Capping the color mean at 132 gives the same result as limiting the
    table index to 117 before the lookup. -/
theorem mean_cap (i : Int) :
    meanSteps[clamped i 117]! = min 132 meanSteps[clamped i 127]! := by
  have all : ∀ j : Nat, j < 128 → meanSteps[min 117 j]! = min 132 meanSteps[j]! := by decide +kernel
  have same : clamped i 117 = min 117 (clamped i 127) := by unfold clamped; omega
  rw [same]
  exact all _ (by unfold clamped; omega)

def steps (s : Segmentation) (q : QuantIndices) : Array ByKind :=
  (Array.range 4).map fun i =>
    let index := s.quantizer[i]! + if s.absolute then 0 else (q.yAc : Int)
    let others := waveSteps[clamped index 127]!
    let second := waveSteps[clamped (index + q.y2Ac) 127]! * 155 / 100
    #[(1, others),
      (2 * meanSteps[clamped (index + q.y2Dc) 127]!, if second < 8 then 8 else second),
      (meanSteps[clamped (index + q.uvDc) 117]!, waveSteps[clamped (index + q.uvAc) 127]!),
      (meanSteps[clamped (index + q.yDc) 127]!, others)]

theorem steps_eq (h : Header) :
    steps h.segmentation h.quant = (Array.range 4).map fun i => stepsOfHeader (h.steps i) := by
  have base (v : Int) : v + (if h.segmentation.absolute then 0 else (h.quant.yAc : Int)) =
      if h.segmentation.absolute then v else (h.quant.yAc : Int) + v := by split <;> omega
  have minimum (v : Nat) : (if v < 8 then 8 else v) = max 8 v := by split <;> omega
  have place (v : Int) : clamped v 127 = (max 0 (min 127 v)).toNat := by unfold clamped; omega
  simp only [steps, mean_cap, minimum, base, place, stepsOfHeader, Header.steps, Int.add_zero]

theorem five (p : StateM Coder Int) :
    ((Array.range 5).mapM fun _ => p) =
      (do let a ← p
          let b ← p
          let c ← p
          let d ← p
          let e ← p
          return #[a, b, c, d, e]) := by
  have list : (Array.range 5).toList = [0, 1, 2, 3, 4] := by decide
  simp only [Array.mapM_eq_mapM_toList, list, List.mapM_cons, List.mapM_nil, map_eq_pure_bind, bind_assoc, pure_bind]

theorem steps_read (s : Segmentation) :
    Reads data quantIndices (readSteps data (Segment.store s)) (steps s) (fun _ => True) := by
  simp only [quantIndices, readSteps, five, bind_assoc, pure_bind]
  apply (Reads.bits 7).bind
  intro base _
  apply (Reads.delta 4).bind
  intro a _
  apply (Reads.delta 4).bind
  intro b _
  apply (Reads.delta 4).bind
  intro c _
  apply (Reads.delta 4).bind
  intro d _
  apply (Reads.delta 4).bind
  intro e _
  exact Reads.result rfl trivial

end HeaderSettings
end Kotsubu.Spec.Vp8.Places
