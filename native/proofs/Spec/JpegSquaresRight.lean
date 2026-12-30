import Spec.JpegStays

/-! # Every whole square that the JPEG writer makes is right

What a machine checks about the compiled code, and what Lean proves from it, comes together here:
- `usual_is_right`: a square whose levels come from the strengths of its samples (`jpeg_divided`, `jpeg_written` and `jpeg_exact`).
- `pushed_is_right`: one with samples behind white and black. The strengths of what is behind are added first, whatever
  they are, and then `square_stays()` says yes (`jpeg_way`, `jpeg_behind` and `jpeg_stays`).

The names are those of proofs in native/test/formulas.mjs, for all numbers. The tables of all qualities are compared by
native/test/readers/jpeg-limits.mjs. What is right: some values that look the same as those of a decoder change the mean by at most an
allowance, and lose at most 1.75 of it beyond half steps of the standard. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares

/-- A decoder rounds the values for which the levels stand, and shows them after cutting them off. -/
def Right (quality : Nat) (color : Bool) (source : Nat → Rat) (decoded : Nat → Int) : Prop :=
  ∃ s : Square, s.source = source ∧ (∀ i, i < 64 → clip (s.shown i) = clip (decoded i)) ∧
    Within (List.range 64) (s.loses (halfStep quality color)) (7 / 4 * allowance quality - 1 / 1000) ∧ distance s.changes 0 ≤ 64 * allowance quality

/-- What z3 knows about the strengths of samples -/
structure Transformed (sample : Nat → Rat) (strength : Nat → Int) : Prop where
  range : ∀ k, k < 64 → -32768 ≤ strength k ∧ strength k ≤ 32767
  near : ∀ k, k < 64 → size (strength k - larger k * waveOf sample k) ≤ larger k * precise k

/-- The numbers of a decoder, for a file with these levels -/
def Decodes (quality : Nat) (color : Bool) (level decoded : Nat → Int) : Prop :=
  ∀ i, i < 64 → distance (decoded i) (valuesOf (fun k => level k * (jpegSteps quality color)[k]!) i) ≤ 1 / 2

theorem usual_is_right {quality : Nat} {color : Bool} {source sample : Nat → Rat} {strength decoded : Nat → Int} (from1 : 1 ≤ quality) (to100 : quality ≤ 100)
    (samples : ∀ i, i < 64 → distance (source i) (sample i) ≤ 518 / 1000) (transformed : Transformed sample strength)
    (decodes : Decodes quality color ((divisionOf quality color).kept strength) decoded) : Right quality color source decoded := by
  have keeps := written_keeps (quality := quality) (color := color) transformed.range transformed.near
  let s : Square := { source, sample, file := valuesOf fun k => (divisionOf quality color).kept strength k * (jpegSteps quality color)[k]!, shown := fun i => decoded i, samples, rounded := decodes }
  refine ⟨s, rfl, fun _ _ => rfl, ?_, square_mean s from1 to100 keeps rfl⟩
  -- Keep the rounding margin for the unnormalised patterns of Loss.wavesOf.
  have positive : 0 < left quality := by have := rest_positive quality; unfold rest at this; grind
  refine loses_little positive s.samples_within s.rounded_within (keeps_within from1 to100 keeps) (fun k hk => ?_)
    (by unfold left; grind)
  have stands : s.file = valuesOf fun k => (divisionOf quality color).kept strength k * (jpegSteps quality color)[k]! := rfl
  rw [stands, waveOf_values _ (List.mem_range.mp hk)]
  exact Rat.le_refl

/-- `kept` in jpeg-writer.c: 0 for a level that is left out, -1 for a weak one, and -2 for all others -/
def Division.leftOut (d : Division) (strength : Nat → Int) (k : Nat) : Int :=
  (if d.none k < (d.quotient strength k).natAbs then -1 else 0) + if d.weak k < (d.quotient strength k).natAbs then -1 else 0

/-- Both ways to say which levels stay are the same. -/
theorem kept_same {d : Division} (order : ∀ k, k < 64 → d.none k ≤ d.weak k) (strength : Nat → Int) {k : Nat} (h : k < 64) :
    levelIn (d.level strength) (d.leftOut strength) k = d.kept strength k := by
  have some_same (i : Nat) (h : i < 64) : (decide (i ≠ 0) && decide (d.leftOut strength places[i]! < 0)) = d.some strength places[i]! := by
    have place := order_places i (List.mem_range.mpr h)
    have order := order _ place.1
    unfold Division.some Division.leftOut
    generalize places[i]! = k at *
    generalize (d.quotient strength k).natAbs = n at *
    generalize d.none k = none at *
    generalize d.weak k = weak at *
    by_cases zero : i = 0
    · simp [zero, place.2.mpr zero]
    · have nonzero : k ≠ 0 := fun h => zero (place.2.mp h)
      by_cases a : none < n <;> by_cases b : weak < n <;> first | (exfalso; omega) | simp [zero, nonzero, a, b]
  have strong_same (i : Nat) (h : i < 64) : (d.some strength places[i]! && decide (d.leftOut strength places[i]! < -1)) =
      (d.some strength places[i]! && decide (d.weak places[i]! < (d.quotient strength places[i]!).natAbs)) := by
    unfold Division.leftOut Division.some
    have order := order _ (order_places i (List.mem_range.mpr h)).1
    generalize places[i]! = k at *
    generalize (d.quotient strength k).natAbs = n at *
    generalize d.none k = none at *
    generalize d.weak k = weak at *
    by_cases a : none < n <;> by_cases b : weak < n <;> first | (exfalso; omega) | simp [a, b]
  have near_same (i j : Nat) (p : Bool) (h : p = true → j < 64) :
      (p && (decide (j ≠ 0) && decide (d.leftOut strength places[j]! < 0))) = (p && d.some strength places[j]!) := by
    cases p
    · rfl
    · rw [some_same j (h rfl)]
  have place := position_right k (List.mem_range.mpr h)
  have same : staysIn (d.leftOut strength) (position k) = d.stays strength (position k) := by
    unfold staysIn Division.stays
    generalize position k = i at *
    have i64 := place.1
    simp only
    rw [some_same i i64, near_same i (i - 2) _ (fun _ => by omega), near_same i (i - 1) _ (fun _ => by omega),
      near_same i (i + 1) _ (fun h => by have := of_decide_eq_true h; omega), near_same i (i + 2) _ (fun h => by have := of_decide_eq_true h; omega)]
    have strong := strong_same i i64
    generalize d.some strength places[i]! = a at *
    cases a
    · rfl
    · simp only [Bool.true_and] at strong ⊢
      rw [strong]
  unfold levelIn Division.kept
  rw [same]

theorem pushed_is_right {quality : Nat} {source sample : Nat → Rat} {strength pushed first parts decoded : Nat → Int}
    (samples : ∀ i, i < 64 → distance (source i) (sample i) ≤ 518 / 1000) (transformed : Transformed sample strength)
    (range : ∀ k, k < 64 → -32768 ≤ pushed k ∧ pushed k ≤ 32767)
    (says : Says quality ((divisionOf quality false).level pushed) ((divisionOf quality false).leftOut pushed) strength first parts)
    (decodes : Decodes quality false ((divisionOf quality false).kept pushed) decoded) : Right quality false source decoded := by
  let d := divisionOf quality false
  have sized {x : Int} (h : -32768 ≤ x ∧ x ≤ 32767) : size (x : Rat) ≤ 32768 := by
    have a := cast_le h.1
    have b := cast_le h.2
    rw [show ((-32768 : Int) : Rat) = -32768 from rfl] at a
    rw [show ((32767 : Int) : Rat) = 32767 from rfl] at b
    rw [size_le]; grind
  have order (k) (_ : k < 64) : d.none k ≤ d.weak k := by
    refine floor_more (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt (power_positive _)))
    show limit _ (own k) (most (leftOut quality false) _ (standardSteps quality false)[k]!) 0 false ≤ limit _ (own k) (most (leftOut quality false) _ (standardSteps quality false)[k]!) 0 true
    generalize own k = own
    generalize most (leftOut quality false) _ (standardSteps quality false)[k]! = most
    unfold limit
    split <;> grind
  refine yes_is_right samples (fun k h => sized (transformed.range k h)) transformed.near (fun k h => ?_) (fun k _ => ?_) says fun i h => ?_
  · obtain ⟨large, few, _⟩ := larger_near k (List.mem_range.mpr h)
    obtain ⟨some, most⟩ := steps_near quality false h
    have right := (wave_right (fits_of large few some most) (strength := pushed k) (up := 1 / 2) (range k h) Rat.le_refl).1
    change size ((d.level pushed k : Int) * ((jpegSteps quality false)[k]! : Rat) - pushed k / larger k) ≤ _ at right
    generalize d.level pushed k = l at *
    generalize (jpegSteps quality false)[k]! = step at *
    have most' : (step : Rat) ≤ 255 := by
      have := Rat.natCast_le_natCast.mpr most
      rwa [show ((255 : Nat) : Rat) = 255 from rfl] at this
    have positive : 0 < larger k := by grind
    have quotient : size ((pushed k : Rat) / larger k) ≤ 1821 := by
      have r := sized (range k h)
      have back : (pushed k : Rat) / larger k * larger k = pushed k := by grind
      rw [size_le] at r ⊢
      constructor <;> refine Rat.le_of_mul_le_mul_right ?_ positive <;> grind
    have unit : 2.0002 / larger k ≤ 1 := by rw [div_le positive]; grind
    have all : size ((l * step : Int) : Rat) ≤ ((2000 : Nat) : Rat) := by
      rw [Rat.intCast_mul, Rat.intCast_natCast, show ((2000 : Nat) : Rat) = 2000 from rfl]
      unfold size at *; grind
    rw [size_whole] at all
    have all := Rat.natCast_le_natCast.mp all
    rw [show l * (8 * (step : Int)) = 8 * (l * step) by rw [← Int.mul_assoc, Int.mul_comm l 8, Int.mul_assoc]]
    omega
  · show d.leftOut pushed k = 0 ∨ d.leftOut pushed k = -1 ∨ d.leftOut pushed k = -2
    unfold Division.leftOut
    split <;> split <;> omega
  · have := decodes i h
    rwa [show (fun k => ((d.kept pushed k : Int) : Rat) * (jpegSteps quality false)[k]!) = _ from rfl,
      show valuesOf (fun k => ((d.kept pushed k : Int) : Rat) * (jpegSteps quality false)[k]!) i =
        valuesOf (fun k => ((levelIn (d.level pushed) (d.leftOut pushed) k : Int) : Rat) * (jpegSteps quality false)[k]!) i from
        congrArg total (List.map_congr_left fun k hk => by simp only [kept_same order pushed (List.mem_range.mp hk)])] at this

end Kotsubu.Spec.JpegWritten
