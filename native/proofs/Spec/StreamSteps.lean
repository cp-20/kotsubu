import Spec.StreamCalls

/-! # What one call of the decompressor can do

A step gives at most 258 bytes, and a copy goes back by at most 32,768. So a reader that keeps so many bytes has
the source of each new one, and there is always a call that stops soon behind the byte that the reader wants, or
that needs the next part of the stream. -/

namespace Kotsubu.Spec.Streams
open Deflate

/- ---- One step ---- -/

theorem bind_try {a : Try α} {g : α → Try β} {v : β} (h : (a >>= g) = .ok v) : ∃ u, a = .ok u ∧ g u = .ok v := by
  cases a with
  | error _ => cases h
  | ok u => exact ⟨u, rfl, h⟩

theorem read_back {value : Read α} {v : α} (h : read value = .ok v) : value = .ok v := by
  cases value with
  | error _ => cases h
  | ok u => cases h; rfl

theorem need_back {holds : Bool} {u : Unit} (h : need holds = .ok u) : holds = true := by
  cases holds with
  | false => cases h
  | true => rfl

theorem pure_back {a b : α} (h : (pure a : Try α) = .ok b) : a = b := by cases h; rfl

theorem lowBits_less {f : File} : ∀ {n i v : Nat}, lowBits f i n = .ok v → v < 2 ^ n
  | 0, i, v, h => by cases h; decide
  | n + 1, i, v, h => by
    rw [lowBits] at h
    obtain ⟨a, one, h⟩ := bind_ok h
    obtain ⟨b, more, h⟩ := bind_ok h
    cases h
    have := lowBits_less more
    unfold lowBit at one
    obtain ⟨c, _, one⟩ := bind_ok one
    cases one
    have := Nat.mod_lt (c / 2 ^ (i % 8)) (show 0 < 2 by decide)
    rw [Nat.pow_succ]; omega

theorem valueOf_most {f : File} {table : Array (Nat × Nat)} {most s i v j : Nat} (all : ∀ e ∈ table, 1 ≤ e.2 ∧ e.2 + 2 ^ e.1 ≤ most + 1)
    (h : valueOf f table s i = .ok (v, j)) : 1 ≤ v ∧ v ≤ most := by
  unfold valueOf at h
  split at h
  · cases h
  · next extra smallest found =>
    obtain ⟨bits, there, h⟩ := bind_try h
    cases h
    have := lowBits_less (read_back there)
    have := all _ (Array.mem_of_getElem? found)
    dsimp only at this
    omega

theorem lengths_most : ∀ e ∈ lengthTable, 1 ≤ e.2 ∧ e.2 + 2 ^ e.1 ≤ 258 + 1 := by decide
theorem distances_most : ∀ e ∈ distanceTable, 1 ≤ e.2 ∧ e.2 + 2 ^ e.1 ≤ 32768 + 1 := by decide

/-- Where byte number p comes from, if this is not too far away -/
def Nearby (p : Nat) : Source → Prop
  | .byte value => value < 256
  | .copy place => place < p ∧ p ≤ place + 32768

/-- What has come between two states -/
def Near (s t : State) : Prop := ∀ p, s.to ≤ p → p < t.to → Nearby p (t.source p)

theorem near_still {s t : State} (to : t.to = s.to) : Near s t ∧ t.to ≤ s.to + 258 :=
  ⟨fun p a b => by omega, by omega⟩

theorem near_add {s u : State} {n : Nat} {source : Nat → Source} (to : u.to = s.to) (few : n ≤ 258)
    (each : ∀ p, s.to ≤ p → Nearby p (source p)) : Near s (u.add n source) ∧ (u.add n source).to ≤ s.to + 258 := by
  refine ⟨fun p a b => ?_, by simp only [State.add]; omega⟩
  simp only [State.add] at b ⊢
  rw [ite_eq_left (by omega)]
  exact each p a

theorem near_behind {s t : State} (h : Near s t ∧ t.to ≤ s.to + 258) : Near s t.behind ∧ t.behind.to ≤ s.to + 258 := h

theorem advance_near {f : File} {s t : State} (h : advance f s = .ok t) : Near s t ∧ t.to ≤ s.to + 258 := by
  unfold advance at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_try h
    obtain ⟨_, _, h⟩ := bind_try h
    obtain ⟨_, _, h⟩ := bind_try h
    cases h; exact near_still rfl
  · unfold start at h
    obtain ⟨_, _, h⟩ := bind_try h
    obtain ⟨_, _, h⟩ := bind_try h
    split at h
    · obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      cases h; split <;> exact near_still rfl
    · cases h; exact near_still rfl
    · obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      cases h; exact near_still rfl
    · cases h
  · obtain ⟨value, one, h⟩ := bind_try h
    have small : value < 256 := by
      have one := read_back one
      unfold byte at one
      split at one
      · cases one; exact UInt8.toNat_lt _
      · cases one
    cases h
    split
    · exact near_behind (near_add rfl (by decide) fun _ _ => small)
    · exact near_add rfl (by decide) fun _ _ => small
  · unfold length at h
    obtain ⟨_, _, h⟩ := bind_try h
    obtain ⟨_, _, h⟩ := bind_try h
    split at h
    · cases h; exact near_still rfl
    · obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      obtain ⟨_, _, h⟩ := bind_try h
      cases h; exact near_still rfl
  · unfold token at h
    obtain ⟨⟨symbol, i⟩, _, h⟩ := bind_try h
    dsimp only at h
    split at h
    · next small => cases h; exact near_add rfl (by decide) fun _ _ => small
    · split at h
      · cases h; exact near_still rfl
      · obtain ⟨⟨length, _⟩, long, h⟩ := bind_try h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_try h
        obtain ⟨⟨distance, _⟩, far, h⟩ := bind_try h
        obtain ⟨_, inside, h⟩ := bind_try h
        have inside : distance ≤ s.to := by simpa using need_back inside
        have := valueOf_most distances_most far
        cases h
        refine near_add rfl (valueOf_most lengths_most long).2 fun p after => ?_
        simp only [Nearby]; omega

theorem step_near (f : File) (s : State) : Near s (step f s) ∧ (step f s).to ≤ s.to + 258 := by
  unfold step
  split
  · exact near_still rfl
  · split
    · next found => exact advance_near found
    · exact near_still rfl

theorem steps_near (f : File) (m : Nat) (s : State) : Near s (steps f m s) := by
  induction m generalizing s with
  | zero => exact fun p a b => by simp only [steps] at b; omega
  | succ m ih =>
    intro p a b
    rw [steps] at b ⊢
    by_cases new : p < (step f s).to
    · rw [(steps_extend f m (step f s)).2 p new]
      exact (step_near f s).1 p a new
    · exact ih (step f s) p (by omega) b

/- ---- What a call can do ---- -/

theorem goes_first {f : File} {s t : State} (possible : (step f s).status ≠ .short) (goes : Goes f (step f s) t) : Goes f s t := by
  induction goes with
  | here => exact .step .here possible
  | step _ next ih => exact .step ih next

/-- If no step lacks bytes, a call can take all of them. -/
theorem goes_steps {f : File} : ∀ {m : Nat} {s : State}, s.status ≠ .short → (steps f m s).status ≠ .short → Goes f s (steps f m s)
  | 0, _, _, _ => .here
  | m + 1, s, now, last => by
    rw [steps] at last ⊢
    have possible : (step f s).status ≠ .short := by
      intro short
      rw [steps_ended f m (by rw [short]; decide)] at last
      exact last short
    exact goes_first possible (goes_steps possible last)

/-- For a stream that has an end, a call with its first bytes can go on until it has enough of the output, until the end, or
    until it needs the bytes behind them. -/
theorem goes_far {got more : File} {stop : Nat} : ∀ (k : Nat) {s : State}, s.status = .running → s.to < stop →
    (steps (got ++ more) k s).status = .complete → ∃ goes, let t := steps got goes s
      t.to < stop + 258 ∧ (t.status = .running ∧ stop ≤ t.to ∨ t.status = .complete ∨
        t.status = .running ∧ t.to < stop ∧ (step got t).status = .short)
  | 0, s, runs, _, over => by rw [steps, runs] at over; cases over
  | k + 1, s, runs, less, over => by
    by_cases short : (step got s).status = .short
    · exact ⟨0, by simp only [steps]; omega, .inr (.inr ⟨runs, less, short⟩)⟩
    have same := pieces got more s short
    rw [steps, same] at over
    have few := (step_near got s).2
    by_cases on : (step got s).status = .running
    · by_cases enough : stop ≤ (step got s).to
      · exact ⟨1, by simp only [steps]; omega, .inl ⟨on, enough⟩⟩
      · obtain ⟨goes, found⟩ := goes_far (stop := stop) k on (by omega) over
        exact ⟨goes + 1, found⟩
    · rw [steps_ended _ k on] at over
      exact ⟨1, by simp only [steps]; omega, .inr (.inl over)⟩

/- ---- What it writes ---- -/

/-- The bytes that a reader appends to its window, one after the other -/
def append (gone : Nat) (source : Nat → Source) (window : List UInt8) (p : Nat) : List UInt8 :=
  window ++ [match source p with | .byte value => value.toUInt8 | .copy place => window.getD (place - gone) 0]

theorem getD_front {a : List UInt8} (b : List UInt8) {p : Nat} (inside : p < a.length) : (a ++ b).getD p 0 = a.getD p 0 := by
  rw [getD_append, ite_eq_left inside]

/-- If the window has all bytes or the last 32,768 of them, the new ones are those that a call writes. -/
theorem written {s t : State} {gone : Nat} {window : List UInt8} (size : gone + window.length = s.to)
    (kept : gone = 0 ∨ 32768 ≤ window.length) (near : Near s t) :
    ∃ part, (List.range' s.to (t.to - s.to)).foldl (append gone t.source) window = window ++ part ∧ part.length = t.to - s.to ∧
      Wrote gone (window ++ part) s t := by
  have each (k : Nat) (few : s.to + k ≤ t.to) : ∃ part, (List.range' s.to k).foldl (append gone t.source) window = window ++ part ∧
      part.length = k ∧ ∀ p, s.to ≤ p → p < s.to + k → match t.source p with
        | .byte value => ((window ++ part).getD (p - gone) 0).toNat = value
        | .copy place => gone ≤ place ∧ place < p ∧ (window ++ part).getD (p - gone) 0 = (window ++ part).getD (place - gone) 0 := by
    induction k with
    | zero => exact ⟨[], by simp, rfl, fun p a b => by omega⟩
    | succ k ih =>
      obtain ⟨part, folded, count, old⟩ := ih (by omega)
      rw [List.range'_1_concat, List.foldl_append, folded, List.foldl_cons, List.foldl_nil, append]
      generalize valueEq : (match t.source (s.to + k) with | .byte value => value.toUInt8 | .copy place => (window ++ part).getD (place - gone) 0) = value
      have long : (window ++ part).length = s.to + k - gone := by rw [List.length_append]; omega
      refine ⟨part ++ [value], by simp, by simp [count], fun p a b => ?_⟩
      rw [← List.append_assoc]
      by_cases earlier : p < s.to + k
      · have here := old p a earlier
        have place : p - gone < (window ++ part).length := by omega
        cases source : t.source p with
        | byte v => rw [source] at here; dsimp only at here ⊢; rw [getD_front _ place]; exact here
        | copy q =>
          rw [source] at here; dsimp only at here ⊢
          obtain ⟨x, y, z⟩ := here
          exact ⟨x, y, by rw [getD_front (a := window ++ part) _ place, getD_front (a := window ++ part) _ (p := q - gone) (by omega)]; exact z⟩
      · obtain rfl : p = s.to + k := by omega
        have new : ((window ++ part) ++ [value]).getD (s.to + k - gone) 0 = value := by
          rw [getD_append, ite_eq_right (by omega), long, Nat.sub_self]; rfl
        have close := near (s.to + k) (by omega) (by omega)
        cases source : t.source (s.to + k) with
        | byte v =>
          rw [source] at valueEq close; dsimp only at valueEq ⊢
          rw [new, ← valueEq]
          exact Nat.mod_eq_of_lt close
        | copy q =>
          rw [source] at valueEq close; dsimp only [Nearby] at valueEq close ⊢
          refine ⟨by omega, close.1, ?_⟩
          rw [new, getD_front (a := window ++ part) _ (by omega)]; exact valueEq.symm
  by_cases more : s.to ≤ t.to
  · obtain ⟨part, folded, count, all⟩ := each (t.to - s.to) (by omega)
    exact ⟨part, folded, count, fun p a b => all p a (by omega)⟩
  · refine ⟨[], ?_, by simp; omega, fun p a b => by omega⟩
    rw [show t.to - s.to = 0 by omega]; simp

/-- info: 'Kotsubu.Spec.Streams.goes_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms goes_far

end Kotsubu.Spec.Streams
