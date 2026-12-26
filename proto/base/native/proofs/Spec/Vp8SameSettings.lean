import Spec.Vp8SameSegments

/-! # The filter and the steps in the header of a VP8 frame

The program in C knows the limits and steps only at one place each, `any.vp8Limit` and `any.vp8Step`. The proof is for any
number there, so it holds for all of them. -/

namespace Kotsubu.Spec.Vp8.HeaderSame

open HeaderFollowed
open Places (Coder bool extra decision nextBits nextSigned readSmoothing readSteps clamped smoothing Segments Smoothing ByKind)

variable {any : Any} {data : File}

deriving instance Inhabited for Places.Smoothing

theorem clamp_same (v : Int) (most : Nat) : (if v ≤ 0 then 0 else if v < most then v else (most : Int)) = (clamped v most : Nat) := by
  unfold clamped
  split
  · omega
  · split <;> omega

/- ---- The filter ---- -/

def filterPart (any : Any) : Part :=
  ⟨fun s => vp8FilterSigned any s != 0, fun s => (vp8FilterBits any s).toNat, vp8FilterAnswer any, fun s => s.saidFilter.index = 13⟩

/-- The place in the array of limits that the program in C watches: a segment, and whether each small block has its own prediction -/
def limitPlace (any : Any) : Nat := (any.vp8Limit % 2 ^ 32).toNat % 8

/-- What it knows there, with each number that has to be in all lanes -/
def limitsThere (any : Any) (s : State) : Smoothing :=
  ⟨(vp8Outer any s).toNat, (vp8Inner any s).toNat, (vp8Interior any s).toNat, (vp8Rough any s).toNat, s.saidFilter.selected.toNat⟩

/-- Numbers that it has read. Those of the changes which are missing stay 0. -/
structure Filter (before : SaidSegments) (i simple level sharpness : Int) (changes : Array Int) (s : State) : Prop where
  index : s.saidFilter.index = i
  simple : s.saidFilter.simple = simple
  level : s.saidFilter.level = level
  sharpness : s.saidFilter.sharpness = sharpness
  changes : ∀ k, k < 8 → s.saidFilter.changes k = if k < changes.size then changes[k]! else 0
  before : s.saidSegments = before

theorem filter_start (s : State) : Filter s.saidSegments 0 0 0 0 #[] (vp8SaysSmoothing any s) := by
  have zeros : ∀ k, k < 8 → (vp8SaysSmoothing any s).saidFilter.changes k = 0 := by
    intro k hk
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals simp [vp8SaysSmoothing]
  exact ⟨by simp [vp8SaysSmoothing], by simp [vp8SaysSmoothing], by simp [vp8SaysSmoothing], by simp [vp8SaysSmoothing],
    fun k hk => by simp [zeros k hk], by simp [vp8SaysSmoothing]⟩

theorem asks_filter {s : State} {i : Nat} (h : s.saidFilter.index = i) (less : i < 13) :
    ¬(filterPart any).over s ∧ (filterPart any).signed s = decide (5 ≤ i) ∧
    (filterPart any).bits s = if i = 1 then 6 else if i = 2 then 3 else if i < 5 then 1 else 6 := by
  refine ⟨by simp only [filterPart, h]; omega, ?_, ?_⟩
  · simp only [filterPart, vp8FilterSigned, h]
    by_cases a : 5 ≤ i <;> simp [a] <;> omega
  · simp only [filterPart, vp8FilterBits, h]
    by_cases a : i = 1
    · simp [a]
    · by_cases b : i = 2
      · simp [b]
      · by_cases c : i < 5
        · have a : ((i : Int) == 1) = false := by simp; omega
          have b : ((i : Int) == 2) = false := by simp; omega
          have c2 : decide ((i : Int) < 5) = true := by simp; omega
          simp [*]
        · have a : ((i : Int) == 1) = false := by simp; omega
          have b : ((i : Int) == 2) = false := by simp; omega
          have c2 : decide ((i : Int) < 5) = false := by simp; omega
          simp [*]

/-- Both limits of a segment -/
def twoLimits (r : Segments) (simple : Bool) (level sharpness : Nat) (changes : Array Int) (i : Nat) : Array Smoothing :=
  let n := clamped (r.level[i]! + if r.absolute then 0 else (level : Int)) 63
  let base := (n : Int) + changes[0]!
  let most := if level = 0 then 0 else 63
  #[smoothing (clamped base most) sharpness simple, smoothing (clamped (base + changes[4]!) most) sharpness simple]

/-- All numbers that both know at the end -/
def limitsOf (r : Segments) (simple : Bool) (level sharpness : Nat) (changes : Array Int) : Bool × Array (Array Smoothing) :=
  (simple, (Array.range 4).map (twoLimits r simple level sharpness changes))

/-- The limits for each level and sharpness -/
theorem limits_table : ∀ simple : Bool, ∀ level : Nat, level < 64 → ∀ sharpness : Nat, sharpness < 8 →
    limitsThere default { (default : State) with saidFilter.simple := simple.toNat, saidFilter.selected := level, saidFilter.sharpness := sharpness } =
      smoothing level sharpness simple := by decide +kernel

theorem limits_right {r : Segments} {s : State} {i : Int} {simple : Bool} {level sharpness : Nat} {changes : Array Int} (sharp : sharpness < 8)
    (know : ∀ k, k < 4 → s.saidSegments.level k = r.level[k]!) (absolute : s.saidSegments.absolute = r.absolute.toNat)
    (h : Filter s.saidSegments i simple.toNat level sharpness changes s) :
    let t := vp8FilterLevel any s
    let all := (limitsOf r simple level sharpness changes).2
    limitsThere any t = all[limitPlace any / 2]![limitPlace any % 2]! ∧ t.saidFilter.simple = simple.toNat ∧ t.saidSegments = s.saidSegments := by
  intro t all
  have less : limitPlace any < 8 := Nat.mod_lt _ (by decide)
  have entry : all[limitPlace any / 2]! = twoLimits r simple level sharpness changes (limitPlace any / 2) := by
    simp only [all, limitsOf]
    rw [getElem!_pos _ _ (by simp; omega), Array.getElem_map, Array.getElem_range]
  let level2 := t.saidFilter.selected.toNat
  have zero : s.saidFilter.changes 0 = changes[0]! := by
    rw [h.changes 0 (by decide)]
    by_cases e : 0 < changes.size
    · simp [e]
    · have : changes = #[] := by simpa using e
      simp [this]
  have four : s.saidFilter.changes 4 = changes[4]! := by
    rw [h.changes 4 (by decide)]
    by_cases e : 4 < changes.size
    · simp [e]
    · simp [e, getElem!_def, Array.getElem?_eq_none (show changes.size ≤ 4 by omega)]
  -- The level at this place
  have selected : t.saidFilter.selected = ((if limitPlace any % 2 = 0 then
        clamped ((clamped (r.level[limitPlace any / 2]! + if r.absolute then 0 else (level : Int)) 63 : Nat) + changes[0]!) (if level = 0 then 0 else 63)
      else clamped ((clamped (r.level[limitPlace any / 2]! + if r.absolute then 0 else (level : Int)) 63 : Nat) + changes[0]! + changes[4]!) (if level = 0 then 0 else 63) : Nat) : Int) := by
    have place : ((any.vp8Limit % 2 ^ 32).toNat % 8) = limitPlace any := by simp only [limitPlace]
    have own : (if (s.saidSegments.absolute != 0) = true then (0 : Int) else level) = if r.absolute then 0 else (level : Int) := by
      rw [absolute]; cases r.absolute <;> simp
    have most : (if (((level : Int) != 0) = true) then (63 : Int) else 0) = ((if level = 0 then 0 else 63 : Nat) : Int) := by
      by_cases e : level = 0 <;> simp [e]
    simp only [t, vp8FilterLevel, place, h.level, zero, four, know _ (show limitPlace any / 2 < 4 by omega), own, most, decide_eq_true_eq]
    by_cases even : limitPlace any % 2 = 0
    · simp only [even, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, Int.add_zero]
      rw [← clamp_same, ← clamp_same]; rfl
    · have odd : (limitPlace any % 2 != 0) = true := by simp; omega
      simp only [even, odd, ite_true, ite_false]
      rw [← clamp_same, ← clamp_same]; rfl
  have bound : level2 < 64 := by
    have cut (v : Int) (most : Nat) : clamped v most ≤ most := by unfold clamped; omega
    show t.saidFilter.selected.toNat < 64
    rw [selected]
    have : (if level = 0 then 0 else 63 : Nat) ≤ 63 := by split <;> omega
    split
    · have := cut ((clamped (r.level[limitPlace any / 2]! + if r.absolute then 0 else (level : Int)) 63 : Nat) + changes[0]!) (if level = 0 then 0 else 63); omega
    · have := cut ((clamped (r.level[limitPlace any / 2]! + if r.absolute then 0 else (level : Int)) 63 : Nat) + changes[0]! + changes[4]!) (if level = 0 then 0 else 63); omega
  have there : limitsThere any t = smoothing level2 sharpness simple := by
    rw [← limits_table simple level2 bound sharpness sharp]
    have a : t.saidFilter.selected = level2 := by
      show _ = ((t.saidFilter.selected.toNat : Nat) : Int)
      rw [selected]; omega
    have b : t.saidFilter.sharpness = sharpness := h.sharpness
    have c : t.saidFilter.simple = simple.toNat := h.simple
    simp only [limitsThere, vp8Outer, vp8Inner, vp8Interior, vp8Rough, a, b, c]
  refine ⟨?_, h.simple, by simp only [t, vp8FilterLevel]⟩
  rw [there, entry]
  show smoothing t.saidFilter.selected.toNat sharpness simple = _
  rw [selected]
  unfold twoLimits
  by_cases even : limitPlace any % 2 = 0
  · simp only [even, ite_true]; simp
  · have odd : limitPlace any % 2 = 1 := by omega
    simp only [odd]; simp

/-- The reader of the filter, from its first number to the last -/
theorem filter_ok (r : Segments) (before : SaidSegments) : Follows (filterPart any) data (Filter before 0 0 0 0 #[])
    (readSmoothing data r) (fun v s => ∃ (simple : Bool) (level sharpness : Nat) (changes : Array Int), sharpness < 8 ∧ s.saidFilter.index = 13 ∧
      Filter before 13 simple.toNat level sharpness changes s ∧ v = limitsOf r simple level sharpness changes) := by
  unfold readSmoothing
  refine Follows.bind (after := fun simple => Filter before 1 simple.toNat 0 0 #[]) (Follows.flag ?_) (fun simple => ?_)
  · intro s h
    obtain ⟨on, sign, size⟩ := asks_filter (any := any) (i := 0) h.index (by decide)
    refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
    have e : (filterPart any).answer s (b.toNat : Nat) = { s with saidFilter.index := 1, saidFilter.simple := b.toNat } := by
      simp [filterPart, vp8FilterAnswer, h.index]
    rw [e]; exact ⟨rfl, rfl, h.level, h.sharpness, h.changes, h.before⟩
  refine Follows.bind (after := fun level : Nat => Filter before 2 simple.toNat level 0 #[]) (Follows.bits 6 ?_) (fun level => ?_)
  · intro s h
    obtain ⟨on, sign, size⟩ := asks_filter (any := any) (i := 1) h.index (by decide)
    refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun v _ => ?_⟩
    have e : (filterPart any).answer s v = { s with saidFilter.index := 2, saidFilter.level := v } := by
      simp [filterPart, vp8FilterAnswer, h.index]
    rw [e]; exact ⟨rfl, h.simple, rfl, h.sharpness, h.changes, h.before⟩
  refine Follows.bind (after := fun (sharpness : Nat) s => sharpness < 8 ∧ Filter before 3 simple.toNat level sharpness #[] s) (Follows.bits 3 ?_) (fun sharpness => ?_)
  · intro s h
    obtain ⟨on, sign, size⟩ := asks_filter (any := any) (i := 2) h.index (by decide)
    refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun v hv => ⟨hv, ?_⟩⟩
    have e : (filterPart any).answer s v = { s with saidFilter.index := 3, saidFilter.sharpness := v } := by
      simp [filterPart, vp8FilterAnswer, h.index]
    rw [e]; exact ⟨rfl, h.simple, h.level, rfl, h.changes, h.before⟩
  -- Without changes, the eight numbers are 0.
  have none (s : State) (sharp : sharpness < 8) (h : Filter before 13 simple.toNat level sharpness #[] s) :
      ∃ (simple2 : Bool) (level2 sharpness2 : Nat) (changes : Array Int), sharpness2 < 8 ∧ s.saidFilter.index = 13 ∧
        Filter before 13 simple2.toNat level2 sharpness2 changes s ∧ limitsOf r simple level sharpness (.replicate 8 0) = limitsOf r simple2 level2 sharpness2 changes := by
    refine ⟨simple, level, sharpness, .replicate 8 0, sharp, h.index, ⟨h.index, h.simple, h.level, h.sharpness, fun k hk => ?_, h.before⟩, rfl⟩
    rw [h.changes k hk]; simp [hk]
  -- One of the two flags before the changes
  have either (i : Nat) (hi : i = 3 ∨ i = 4) : ∀ s, (sharpness < 8 ∧ Filter before i simple.toNat level sharpness #[] s) →
      ¬(filterPart any).over s ∧ (filterPart any).signed s = false ∧ (filterPart any).bits s = 1 ∧ ∀ b : Bool,
        (fun (b : Bool) s => sharpness < 8 ∧ Filter before (if b then i + 1 else 13 : Nat) simple.toNat level sharpness #[] s) b ((filterPart any).answer s b.toNat) := by
    intro s h
    obtain ⟨sharp, h⟩ := h
    obtain ⟨on, sign, size⟩ := asks_filter (any := any) (i := i) h.index (by omega)
    refine ⟨on, by rw [sign]; simp; omega, by rw [size]; rcases hi with rfl | rfl <;> decide, fun b => ⟨sharp, ?_⟩⟩
    have e : (filterPart any).answer s (b.toNat : Nat) = { s with saidFilter.index := (if b then i + 1 else 13 : Nat) } := by
      rcases hi with rfl | rfl <;> cases b <;> simp [filterPart, vp8FilterAnswer, h.index]
    rw [e]; exact ⟨rfl, h.simple, h.level, h.sharpness, h.changes, h.before⟩
  refine Follows.bind (after := fun (b : Bool) s => sharpness < 8 ∧ Filter before ((if b then 3 + 1 else 13 : Nat) : Int) simple.toNat level sharpness #[] s) (Follows.flag (either 3 (.inl rfl))) (fun enabled => ?_)
  cases enabled with
  | false =>
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    exact Follows.result (fun s h => none s h.1 h.2)
  | true =>
    simp only [ite_true, bind_assoc]
    refine Follows.bind (after := fun (b : Bool) s => sharpness < 8 ∧ Filter before ((if b then 4 + 1 else 13 : Nat) : Int) simple.toNat level sharpness #[] s) (Follows.flag (either 4 (.inr rfl))) (fun update => ?_)
    cases update with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact Follows.result (fun s h => none s h.1 h.2)
    | true =>
      simp only [ite_true, bind_assoc, pure_bind]
      refine Follows.bind (Follows.weaken (Follows.each
        (fun xs s => sharpness < 8 ∧ Filter before (5 + xs.size : Nat) simple.toNat level sharpness xs s) (fun _ => nextSigned data 6) 8 ?_)
        (fun s h => h) (fun _ _ h => h)) (fun changes => ?_)
      · intro xs less
        refine Follows.delta 6 (fun s h => ?_)
        obtain ⟨sharp, h⟩ := h
        obtain ⟨on, sign, size⟩ := asks_filter (any := any) (i := 5 + xs.size) h.index (by omega)
        refine ⟨on, by rw [sign]; simp, ?_, fun v => ⟨sharp, ?_⟩⟩
        · rw [size, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have e : (filterPart any).answer s v = { s with
            saidFilter.index := (5 + xs.size : Nat) + 1, saidFilter.changes := fun k => if k = xs.size then v else s.saidFilter.changes k } := by
          have n0 : (((5 + xs.size : Nat) : Int) == 0) = false := by simp; omega
          have n1 : (((5 + xs.size : Nat) : Int) == 1) = false := by simp; omega
          have n2 : (((5 + xs.size : Nat) : Int) == 2) = false := by simp; omega
          have n5 : decide (((5 + xs.size : Nat) : Int) ≥ 5) = true := by simp; omega
          have i : (((5 + xs.size : Nat) : Int) - 5).toNat = xs.size := by omega
          simp only [filterPart, vp8FilterAnswer, h.index, n0, n1, n2, n5, i, Bool.false_eq_true, ite_false, ite_true]
        rw [e]
        refine ⟨by simp; omega, h.simple, h.level, h.sharpness, fun k hk => ?_, h.before⟩
        show (if k = xs.size then v else s.saidFilter.changes k) = _
        rw [Places.pushed, Array.size_push, h.changes k hk]
        by_cases here : k = xs.size
        · simp [here]
        · by_cases lower : k < xs.size
          · simp [here, lower, show k < xs.size + 1 by omega]
          · simp [here, lower, show ¬k < xs.size + 1 by omega]
      · refine Follows.result (fun s h => ?_)
        obtain ⟨eight, sharp, h⟩ := h
        rw [eight] at h
        exact ⟨simple, level, sharpness, changes, sharp, h.index, h, rfl⟩

/- ---- The steps ---- -/

def quantPart (any : Any) : Part := ⟨fun _ => true, fun _ => 4, vp8QuantAnswer any, fun s => s.saidQuant.count = 5⟩

/-- The segment, the kind of a block, and which one of two steps -/
def stepPlace (any : Any) : Nat := (any.vp8Step % 2 ^ 32).toNat % 32

structure Quant (before : SaidSegments) (base : Int) (changes : Array Int) (s : State) : Prop where
  count : s.saidQuant.count = changes.size
  base : s.saidQuant.base = base
  changes : ∀ k, k < changes.size → s.saidQuant.changes k = changes[k]!
  before : s.saidSegments = before

theorem quant_ok (before : SaidSegments) (base : Int) : Follows (quantPart any) data (Quant before base #[])
    ((Array.range 5).mapM fun _ => nextSigned data 4) (fun xs s => xs.size = 5 ∧ Quant before base xs s) := by
  refine Follows.each (Quant before base) _ 5 (fun xs less => ?_)
  refine Follows.delta 4 (fun s h => ⟨?_, rfl, rfl, fun v => ?_⟩)
  · show ¬s.saidQuant.count = 5
    rw [h.count]; omega
  have i : s.saidQuant.count.toNat = xs.size := by rw [h.count]; omega
  refine ⟨?_, h.base, fun k hk => ?_, h.before⟩
  · simp [quantPart, vp8QuantAnswer, h.count]
  · simp only [quantPart, vp8QuantAnswer, i]
    rw [Places.pushed]
    by_cases here : k = xs.size
    · simp [here]
    · simp only [here, ite_false]; exact h.changes k (by simp at hk; omega)

/-- The steps of a segment -/
def stepsFor (r : Segments) (base : Nat) (changes : Array Int) (i : Nat) : ByKind :=
  let index := r.step[i]! + if r.absolute then 0 else (base : Int)
  let others := waveSteps[clamped index 127]!
  let second := waveSteps[clamped (index + changes[2]!) 127]! * 155 / 100
  #[(1, others),
    (2 * meanSteps[clamped (index + changes[1]!) 127]!, if second < 8 then 8 else second),
    (meanSteps[clamped (index + changes[3]!) 117]!, waveSteps[clamped (index + changes[4]!) 127]!),
    (meanSteps[clamped (index + changes[0]!) 127]!, others)]

theorem dc_table : ∀ i, i < 128 → vp8DcSteps[i]! = meanSteps[i]! := by decide +kernel
theorem ac_table : ∀ i, i < 128 → vp8AcSteps[i]! = waveSteps[i]! := by decide +kernel

theorem cut (v : Int) {most : Nat} (hm : most < 128) : clamped v most < 128 := by unfold clamped; omega
theorem dc (v : Int) : vp8DcSteps[clamped v 127]! = meanSteps[clamped v 127]! := dc_table _ (cut v (by decide))
theorem dc2 (v : Int) : vp8DcSteps[clamped v 117]! = meanSteps[clamped v 117]! := dc_table _ (cut v (by decide))
theorem ac (v : Int) : vp8AcSteps[clamped v 127]! = waveSteps[clamped v 127]! := ac_table _ (cut v (by decide))

/-- The step of any kind for this index, as the program in C asks for it -/
theorem step_of {s : State} {changes : Array Int} (index : Int) (five : changes.size = 5) (know : ∀ k, k < changes.size → s.saidQuant.changes k = changes[k]!) :
    vp8StepOf any s index = (let k := stepPlace any % 8
      if k = 0 then 1 else if k = 2 then 2 * meanSteps[clamped (index + changes[1]!) 127]!
      else if k = 3 then (if waveSteps[clamped (index + changes[2]!) 127]! * 155 / 100 < 8 then 8 else waveSteps[clamped (index + changes[2]!) 127]! * 155 / 100)
      else if k = 4 then meanSteps[clamped (index + changes[3]!) 117]! else if k = 5 then waveSteps[clamped (index + changes[4]!) 127]!
      else if k = 6 then meanSteps[clamped (index + changes[0]!) 127]! else waveSteps[clamped index 127]! : Nat) := by
  have place : ((any.vp8Step % 2 ^ 32).toNat % 32) = stepPlace any := by simp only [stepPlace]
  have change (k : Nat) (hk : k < 5) : s.saidQuant.changes k = changes[k]! := know k (by omega)
  have whole (n : Nat) : (n : Int).toNat = n := by omega
  have c127 (v : Int) : (if v ≤ 0 then 0 else if v < 127 then v else 127) = ((clamped v 127 : Nat) : Int) := clamp_same v 127
  have c117 (v : Int) : (if v ≤ 0 then 0 else if v < 117 then v else 117) = ((clamped v 117 : Nat) : Int) := clamp_same v 117
  have wave (v : Nat) : ((v : Int) * 155).tdiv 100 = ((v * 155 / 100 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have less : stepPlace any % 8 < 8 := Nat.mod_lt _ (by decide)
  have small := Int.bmod_eq_of_le (n := ((stepPlace any % 8 : Nat) : Int)) (m := 2 ^ 32) (by omega) (by omega)
  -- simp doesn't end with the function itself, because of the 2 ^ 32 in it.
  unfold vp8StepOf
  rw [place, small]
  simp only [change 0 (by decide), change 1 (by decide), change 2 (by decide), change 3 (by decide), change 4 (by decide),
    decide_eq_true_eq, c127, c117, whole, dc, dc2, ac, wave, beq_iff_eq]
  generalize stepPlace any % 8 = k at less
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  all_goals simp
  split <;> split <;> omega

theorem steps_right {r : Segments} {s : State} {base : Nat} {changes : Array Int} (five : changes.size = 5)
    (know : ∀ k, k < 4 → s.saidSegments.step k = r.step[k]!) (absolute : s.saidSegments.absolute = r.absolute.toNat)
    (h : Quant s.saidSegments base changes s) :
    let two := (stepsFor r base changes (stepPlace any / 8))[stepPlace any / 2 % 4]!
    (vp8QuantStep any s).saidQuant.selected = (if stepPlace any % 2 = 0 then two.1 else two.2 : Nat) := by
  have less : stepPlace any < 32 := Nat.mod_lt _ (by decide)
  have place : ((any.vp8Step % 2 ^ 32).toNat % 32) = stepPlace any := by simp only [stepPlace]
  have own : (if (s.saidSegments.absolute != 0) = true then (0 : Int) else base) = if r.absolute then 0 else (base : Int) := by
    rw [absolute]; cases r.absolute <;> simp
  have there : (vp8QuantStep any s).saidQuant.selected = vp8StepOf any s (r.step[stepPlace any / 8]! + if r.absolute then 0 else (base : Int)) := by
    simp only [vp8QuantStep, place, know _ (show stepPlace any / 8 < 4 by omega), h.base, own]
  rw [there, step_of _ five h.changes]
  unfold stepsFor
  generalize r.step[stepPlace any / 8]! + (if r.absolute = true then 0 else (base : Int)) = index
  have cases8 : stepPlace any % 8 = 2 * (stepPlace any / 2 % 4) + stepPlace any % 2 := by omega
  have kind : stepPlace any / 2 % 4 < 4 := by omega
  have which : stepPlace any % 2 < 2 := by omega
  rw [cases8]
  generalize stepPlace any / 2 % 4 = k at kind ⊢
  generalize stepPlace any % 2 = j at which ⊢
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp

end Kotsubu.Spec.Vp8.HeaderSame
