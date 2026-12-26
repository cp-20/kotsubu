import Spec.Vp8SameNumbers

/-! # The segments in the header of a VP8 frame -/

namespace Kotsubu.Spec.Vp8.HeaderSame

open HeaderFollowed
open Places (Coder bool extra decision nextBits nextSigned readSegments readSmoothing readSteps clamped smoothing Segments Smoothing ByKind)

variable {any : Any} {data : File}

theorem byte {v : Nat} (h : v < 256) : ((v : Int) % 2 ^ 8).toNat = v := by omega
theorem byte2 {v : Nat} (h : v < 256) : ((v : Int) % 256).toNat = v := by omega

/- ---- Segments ---- -/

def segmentPart (any : Any) : Part :=
  ⟨fun s => vp8SegmentSigned any s != 0, fun s => (vp8SegmentBits any s).toNat, vp8SegmentAnswer any, fun s => s.saidSegments.question = 8⟩

/-- What the program in C knows about segments at the end -/
structure KnowSegments (r : Segments) (s : State) : Prop where
  absolute : s.saidSegments.absolute = r.absolute.toNat
  step : ∀ k, k < 4 → s.saidSegments.step k = r.step[k]!
  level : ∀ k, k < 4 → s.saidSegments.level k = r.level[k]!
  map : s.saidProbs.map ≠ 0 ↔ r.probs.isSome
  segment : ∀ a ∈ r.probs, ∀ k, k < 3 → s.saidProbs.segment k = a[k]!

/-- and between two numbers -/
structure At (q i : Int) (absolute : Bool) (step level : Array Int) (map : Bool) (probs : Array Nat) (s : State) : Prop where
  question : s.saidSegments.question = q
  index : s.saidSegments.index = i
  absolute : s.saidSegments.absolute = absolute.toNat
  step : ∀ k, k < step.size → s.saidSegments.step k = step[k]!
  level : ∀ k, k < level.size → s.saidSegments.level k = level[k]!
  map : s.saidProbs.map = map.toNat
  segment : ∀ k, k < 3 → s.saidProbs.segment k = if k < probs.size then probs[k]! else 255

def none4 : Array Int := #[0, 0, 0, 0]

structure Fresh (s : State) : Prop where
  question : s.saidSegments.question = 0
  index : s.saidSegments.index = 0
  absolute : s.saidSegments.absolute = 0
  step : ∀ k, k < 4 → s.saidSegments.step k = 0
  level : ∀ k, k < 4 → s.saidSegments.level k = 0
  map : s.saidProbs.map = 0

theorem four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, i < 4 → P i := by
  intro i hi
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals assumption

theorem segments_start (s : State) : Fresh (vp8SaysSegments any s) := by
  refine ⟨?_, ?_, ?_, four ?_ ?_ ?_ ?_, four ?_ ?_ ?_ ?_, ?_⟩ <;> simp [vp8SaysSegments]

theorem none4_get : ∀ k, k < 4 → none4[k]! = 0 := by decide

/-- The two facts about the next number -/
theorem asks {s : State} {q : Int} (h : s.saidSegments.question = q) (on : q ≠ 8) :
    ¬(segmentPart any).over s ∧ (segmentPart any).signed s = decide (q = 4 ∨ q = 5) ∧
    (segmentPart any).bits s = if q = 4 then 7 else if q = 5 then 6 else if q = 7 then 8 else 1 := by
  refine ⟨by simp [segmentPart, h, on], ?_, ?_⟩
  · simp only [segmentPart, vp8SegmentSigned, h]
    by_cases a : q = 4 <;> by_cases b : q = 5 <;> simp [a, b]
  · simp only [segmentPart, vp8SegmentBits, h]
    by_cases a : q = 4
    · simp [a]
    · by_cases b : q = 5
      · simp [b]
      · by_cases c : q = 7 <;> simp [a, b, c]

/-- The probabilities of a map -/
theorem map_ok (map : Bool) (r : Segments) (empty : r.probs = none) (h1 : r.step.size = 4) (h2 : r.level.size = 4) :
    Follows (segmentPart any) data (At (if map then 6 else 8) 0 r.absolute r.step r.level map #[])
      (do if !map then return r
          let probs ← (Array.range 3).mapM fun _ => do
            if ← decision data 128 then nextBits data 8 else return 255
          return { r with probs := some probs })
      (fun r s => s.saidSegments.question = 8 ∧ KnowSegments r s) := by
  cases map with
  | false =>
    simp only [Bool.not_false, ite_true]
    refine Follows.result (fun s h => ⟨h.question, h.absolute, ?_, ?_, ?_, ?_⟩)
    · intro k hk; exact h.step k (by omega)
    · intro k hk; exact h.level k (by omega)
    · simp [h.map, empty]
    · simp [empty]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine Follows.bind (Follows.weaken (Follows.each
      (fun xs => At (if xs.size = 3 then 8 else 6) xs.size r.absolute r.step r.level true xs)
      (fun _ => do if ← decision data 128 then nextBits data 8 else return 255) 3 ?_) (fun s h => h) (fun _ _ h => h)) (fun xs => ?_)
    · intro xs less
      have three : ¬xs.size = 3 := by omega
      simp only [three, ite_false, Array.size_push]
      -- Behind either number of a segment
      have pushed (s : State) (v : Nat) (hv : v < 256) (absolute : s.saidSegments.absolute = r.absolute.toNat)
          (index : s.saidSegments.index = xs.size)
          (step : ∀ k, k < r.step.size → s.saidSegments.step k = r.step[k]!) (level : ∀ k, k < r.level.size → s.saidSegments.level k = r.level[k]!)
          (map : s.saidProbs.map = true.toNat) (segment : ∀ k, k < 3 → s.saidProbs.segment k = if k = xs.size then v else if k < xs.size then xs[k]! else 255) :
          At (if xs.size + 1 = 3 then 8 else 6) (xs.size + 1 : Nat) r.absolute r.step r.level true (xs.push v) (vp8SegmentNext any s) := by
        refine ⟨?_, ?_, absolute, step, level, map, ?_⟩
        · simp only [vp8SegmentNext, index]
          by_cases last : xs.size + 1 = 3
          · have : ((xs.size : Int) + 1 == 3) = true := by simp; omega
            simp [last, this]
          · have : ((xs.size : Int) + 1 == 3) = false := by simp; omega
            simp [last, this]
        · simp [vp8SegmentNext, index]
        · intro k hk
          have e : (vp8SegmentNext any s).saidProbs.segment k = s.saidProbs.segment k := rfl
          rw [e, segment k hk, Array.size_push, Places.pushed]
          by_cases here : k = xs.size
          · simp [here]
          · by_cases lower : k < xs.size
            · simp [here, lower, show k < xs.size + 1 by omega]
            · simp [here, lower, show ¬k < xs.size + 1 by omega]
      refine Follows.bind (after := fun b => if b then At 7 xs.size r.absolute r.step r.level true xs else
        At (if xs.size + 1 = 3 then 8 else 6) (xs.size + 1 : Nat) r.absolute r.step r.level true (xs.push 255)) (Follows.flag ?_) (fun b => ?_)
      · intro s h
        obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
        refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
        cases b with
        | true =>
          have e : (segmentPart any).answer s (true.toNat : Nat) = { s with saidSegments.question := 7 } := by
            simp [segmentPart, vp8SegmentAnswer, h.question]
          simp only [ite_true]
          rw [e]
          exact ⟨rfl, h.index, h.absolute, h.step, h.level, h.map, h.segment⟩
        | false =>
          have e : (segmentPart any).answer s (false.toNat : Nat) = vp8SegmentNext any s := by
            simp [segmentPart, vp8SegmentAnswer, h.question]
          simp only [Bool.false_eq_true, ite_false]
          rw [e]
          refine pushed s 255 (by decide) h.absolute h.index h.step h.level h.map (fun k hk => ?_)
          rw [h.segment k hk]
          by_cases here : k = xs.size
          · simp [here]
          · simp [here]
      · cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          exact Follows.result (fun s h => h)
        | true =>
          simp only [ite_true]
          refine Follows.bits 8 (fun s h => ?_)
          obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
          refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun v hv => ?_⟩
          have hv : v < 256 := hv
          have i : s.saidSegments.index.toNat = xs.size := by rw [h.index]; omega
          have e : (segmentPart any).answer s v =
              vp8SegmentNext any { s with saidProbs.segment := fun k => if k = xs.size then v else s.saidProbs.segment k } := by
            simp [segmentPart, vp8SegmentAnswer, h.question, i, byte2 hv]
          rw [e]
          refine pushed _ v hv h.absolute h.index h.step h.level h.map (fun k hk => ?_)
          show (if k = xs.size then v else s.saidProbs.segment k) = _
          rw [h.segment k hk]
    · refine Follows.result (fun s h => ?_)
      obtain ⟨three, h⟩ := h
      simp only [three, ite_true] at h
      refine ⟨h.question, h.absolute, fun k hk => h.step k (by omega), fun k hk => h.level k (by omega), by simp [h.map], ?_⟩
      intro a ha k hk
      obtain rfl : xs = a := by simpa using ha
      rw [h.segment k hk, ite_eq_left (by omega)]

/-- Numbers with a sign for the four segments -/
theorem steps_read (absolute map : Bool) : Follows (segmentPart any) data (At 4 0 absolute #[] #[] map #[])
    ((Array.range 4).mapM fun _ => nextSigned data 7) (fun xs s => xs.size = 4 ∧ At 5 0 absolute xs #[] map #[] s) := by
  refine Follows.weaken (Follows.each (fun xs => At (if xs.size = 4 then 5 else 4) (if xs.size = 4 then 0 else (xs.size : Int)) absolute xs #[] map #[]) _ 4 ?_)
    (fun s h => h) (fun xs s h => ⟨h.1, by simpa only [h.1, ite_true] using h.2⟩)
  intro xs less
  have no : ¬xs.size = 4 := by omega
  simp only [no, ite_false, Array.size_push]
  refine Follows.delta 7 (fun s h => ?_)
  obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
  refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun v => ?_⟩
  have i : s.saidSegments.index.toNat = xs.size := by rw [h.index]; omega
  have table : ∀ k, k < (xs.push v).size → (if k = xs.size then v else s.saidSegments.step k) = (xs.push v)[k]! := by
    intro k hk
    rw [Places.pushed]
    by_cases here : k = xs.size
    · simp [here]
    · simp only [here, ite_false]; exact h.step k (by simp at hk; omega)
  by_cases last : xs.size = 3
  · have three : (s.saidSegments.index == 3) = true := by rw [h.index]; simp [last]
    have e : (segmentPart any).answer s v = { s with
        saidSegments.step := fun k => if k = xs.size then v else s.saidSegments.step k, saidSegments.index := 0, saidSegments.question := 5 } := by
      simp [segmentPart, vp8SegmentAnswer, h.question, three, i]
    rw [e]
    exact ⟨by simp [last], by simp [last], h.absolute, table, fun k hk => by simp at hk, h.map, h.segment⟩
  · have three : (s.saidSegments.index == 3) = false := by rw [h.index]; simp; omega
    have e : (segmentPart any).answer s v = { s with
        saidSegments.step := fun k => if k = xs.size then v else s.saidSegments.step k, saidSegments.index := s.saidSegments.index + 1, saidSegments.question := 4 } := by
      simp [segmentPart, vp8SegmentAnswer, h.question, three, i]
    rw [e]
    have more : ¬xs.size + 1 = 4 := by omega
    exact ⟨by simp [more], by simp [more, h.index], h.absolute, table, fun k hk => by simp at hk, h.map, h.segment⟩

theorem levels_read (absolute map : Bool) (step : Array Int) : Follows (segmentPart any) data (At 5 0 absolute step #[] map #[])
    ((Array.range 4).mapM fun _ => nextSigned data 6) (fun xs s => xs.size = 4 ∧ At (if map then 6 else 8) 0 absolute step xs map #[] s) := by
  refine Follows.weaken (Follows.each (fun xs => At (if xs.size = 4 then (if map then 6 else 8) else 5) (if xs.size = 4 then 0 else (xs.size : Int)) absolute step xs map #[]) _ 4 ?_)
    (fun s h => h) (fun xs s h => ⟨h.1, by simpa only [h.1, ite_true] using h.2⟩)
  intro xs less
  have no : ¬xs.size = 4 := by omega
  simp only [no, ite_false, Array.size_push]
  refine Follows.delta 6 (fun s h => ?_)
  obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
  refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun v => ?_⟩
  have i : s.saidSegments.index.toNat = xs.size := by rw [h.index]; omega
  have table : ∀ k, k < (xs.push v).size → (if k = xs.size then v else s.saidSegments.level k) = (xs.push v)[k]! := by
    intro k hk
    rw [Places.pushed]
    by_cases here : k = xs.size
    · simp [here]
    · simp only [here, ite_false]; exact h.level k (by simp at hk; omega)
  by_cases last : xs.size = 3
  · have e : (segmentPart any).answer s v = vp8SaysMap any { s with
        saidSegments.level := fun k => if k = xs.size then v else s.saidSegments.level k, saidSegments.index := s.saidSegments.index + 1 } := by
      simp [segmentPart, vp8SegmentAnswer, h.question, i, h.index, last]
    rw [e]
    refine ⟨?_, ?_, h.absolute, h.step, table, h.map, h.segment⟩
    · cases map <;> simp [vp8SaysMap, h.map, last]
    · simp [vp8SaysMap, last]
  · have e : (segmentPart any).answer s v = { s with
        saidSegments.level := fun k => if k = xs.size then v else s.saidSegments.level k, saidSegments.index := s.saidSegments.index + 1 } := by
      have : ((xs.size : Int) + 1 == 4) = false := by simp; omega
      simp [segmentPart, vp8SegmentAnswer, h.question, i, h.index, this]
    rw [e]
    refine ⟨?_, ?_, h.absolute, h.step, table, h.map, h.segment⟩
    · simp [show ¬xs.size + 1 = 4 by omega, h.question]
    · simp [show ¬xs.size + 1 = 4 by omega, h.index]

theorem segments_ok : Follows (segmentPart any) data Fresh (readSegments data) (fun r s => s.saidSegments.question = 8 ∧ KnowSegments r s) := by
  unfold readSegments
  refine Follows.bind (after := fun b s => if b then At 1 0 false none4 none4 false #[] s else s.saidSegments.question = 8 ∧ KnowSegments {} s) (Follows.flag ?_) (fun b => ?_)
  · intro s h
    obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
    refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
    cases b with
    | false =>
      have e : (segmentPart any).answer s (false.toNat : Nat) = { s with saidSegments.used := 0, saidSegments.question := 8 } := by
        simp [segmentPart, vp8SegmentAnswer, h.question]
      simp only [Bool.false_eq_true, ite_false]
      rw [e]
      refine ⟨rfl, h.absolute, fun k hk => (h.step k hk).trans (none4_get k hk).symm, fun k hk => (h.level k hk).trans (none4_get k hk).symm, ?_, ?_⟩
      · show s.saidProbs.map ≠ 0 ↔ _
        rw [h.map]; simp
      · intro a ha; cases ha
    | true =>
      simp only [ite_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [segmentPart, vp8SegmentAnswer, h.question]
      · simp [segmentPart, vp8SegmentAnswer, h.question, h.index]
      · simp [segmentPart, vp8SegmentAnswer, h.question, h.absolute]
      · intro k hk
        rw [none4_get k hk, ← h.step k hk]
        simp [segmentPart, vp8SegmentAnswer, h.question]
      · intro k hk
        rw [none4_get k hk, ← h.level k hk]
        simp [segmentPart, vp8SegmentAnswer, h.question]
      · simp [segmentPart, vp8SegmentAnswer, h.question, h.map]
      · intro k hk
        obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        all_goals simp [segmentPart, vp8SegmentAnswer, h.question]
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    exact Follows.result (fun s h => h)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    refine Follows.bind (after := fun map => At 2 0 false none4 none4 map #[]) (Follows.flag ?_) (fun map => ?_)
    · intro s h
      obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
      refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
      have e : (segmentPart any).answer s (b.toNat : Nat) = { s with saidProbs.map := b.toNat, saidSegments.question := 2 } := by
        simp [segmentPart, vp8SegmentAnswer, h.question]
      rw [e]
      exact ⟨rfl, h.index, h.absolute, h.step, h.level, rfl, h.segment⟩
    refine Follows.bind (after := fun b => if b then At 3 0 false none4 none4 map #[] else At (if map then 6 else 8) 0 false none4 none4 map #[]) (Follows.flag ?_) (fun b => ?_)
    · intro s h
      obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
      refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
      cases b with
      | true =>
        have e : (segmentPart any).answer s (true.toNat : Nat) = { s with saidSegments.question := 3 } := by simp [segmentPart, vp8SegmentAnswer, h.question]
        simp only [ite_true]
        rw [e]
        exact ⟨rfl, h.index, h.absolute, h.step, h.level, h.map, h.segment⟩
      | false =>
        have e : (segmentPart any).answer s (false.toNat : Nat) = vp8SaysMap any s := by simp [segmentPart, vp8SegmentAnswer, h.question]
        simp only [Bool.false_eq_true, ite_false]
        rw [e]
        refine ⟨?_, rfl, h.absolute, h.step, h.level, h.map, h.segment⟩
        cases map <;> simp [vp8SaysMap, h.map]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact map_ok map {} rfl rfl rfl
    | true =>
      simp only [ite_true, bind_assoc, pure_bind]
      refine Follows.bind (after := fun absolute => At 4 0 absolute none4 none4 map #[]) (Follows.flag ?_) (fun absolute => ?_)
      · intro s h
        obtain ⟨on, sign, size⟩ := asks (any := any) h.question (by decide)
        refine ⟨on, by rw [sign]; decide, by rw [size]; decide, fun b => ?_⟩
        have e : (segmentPart any).answer s (b.toNat : Nat) = { s with saidSegments.absolute := b.toNat, saidSegments.question := 4 } := by
          simp [segmentPart, vp8SegmentAnswer, h.question]
        rw [e]
        exact ⟨rfl, h.index, rfl, h.step, h.level, h.map, h.segment⟩
      have less (s : State) (h : At 4 0 absolute none4 none4 map #[] s) : At 4 0 absolute #[] #[] map #[] s :=
        ⟨h.question, h.index, h.absolute, fun k hk => by simp at hk, fun k hk => by simp at hk, h.map, h.segment⟩
      refine Follows.bind (Follows.weaken (steps_read absolute map) less (fun _ _ h => h)) (fun step => ?_)
      refine Follows.given (fun four => ?_)
      refine Follows.bind (levels_read absolute map step) (fun level => ?_)
      exact Follows.given (fun four2 => map_ok map ⟨none, absolute, step, level⟩ rfl four four2)

end Kotsubu.Spec.Vp8.HeaderSame
