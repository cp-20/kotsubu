import Spec.Vp8lSlotVisits

/-! # Stopping in the middle of a WebP tile line

Two calls can split the list of requests anywhere. The circular
probe determines both the slot and the next hand, so the whole
state at the split is unique. Every earlier request is still a
hit with the original bytes, even if the caller stops there. -/

namespace Kotsubu.Spec.Vp8l.SlotExact
open Tiles SlotBytes SlotLine SlotVisits

variable {slots k : Nat} {ks xs ys seen : List Nat}
  {s t u : SlotLine.State slots ks} {fetch source : Bank}

theorem unique (a : Visits fetch s xs t) (b : Visits fetch s xs u) : t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | step _ chosen _ _ ih =>
    cases b with
    | step _ other _ rest =>
      rw [chosen] at other
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj other)
      exact ih rest

theorem join (a : Visits fetch s xs t) (b : Visits fetch t ys u) :
    Visits fetch s (xs ++ ys) u := by
  induction a with
  | done => exact b
  | step used chosen c _ ih => exact .step used chosen c (ih b)

theorem split (v : Visits fetch s (xs ++ ys) t) :
    ∃ u, Visits fetch s xs u ∧ Visits fetch u ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .done s, v⟩
  | cons k xs ih =>
    cases v with
    | step used chosen c rest =>
      obtain ⟨u, first, last⟩ := ih rest
      exact ⟨u, .step used chosen c first, last⟩

theorem needed (v : Visits fetch s xs t) : ∀ k ∈ xs, k ∈ ks := by
  induction v with
  | done => simp
  | step used _ _ _ ih => exact List.forall_mem_cons.mpr ⟨used, ih⟩

theorem cost (v : Visits fetch s xs t) :
    t.misses.length ≤ xs.length + s.misses.length := by
  induction v with
  | done => simp
  | step _ _ _ _ ih =>
    simp only [store, charge] at ih
    rw [List.length_cons]
    split at ih
    · omega
    · rw [List.length_cons] at ih
      omega

theorem ready (v : Visits fetch s xs t) (start : Ready s source seen)
    (cap : (names ks).length ≤ slots) (file : ∀ k ∈ ks, fetch k = source k) :
    Ready t source (xs.reverse ++ seen) := by
  obtain ⟨_, other, right⟩ := serve start cap file (needed v)
  rw [unique v other]
  exact right

theorem paused (all : Visits fetch s (xs ++ ys) t) (part : Visits fetch s xs u)
    (start : Ready s source seen) (cap : (names ks).length ≤ slots)
    (file : ∀ k ∈ ks, fetch k = source k) (earlier : k ∈ xs) :
    Visits fetch u ys t ∧ u.dir.hit k ∧ u.bank (u.dir.slot k) = source k ∧
      SlotSearch.find u.dir k u.hand = some (u.dir.slot k, u.hand) ∧ charge u k = u.misses := by
  obtain ⟨_, first, rest⟩ := split all
  exact ⟨(unique first part) ▸ rest, after (ready part start cap file) earlier⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms needed

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cost

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

/-- info: 'Kotsubu.Spec.Vp8l.SlotExact.paused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paused

end Kotsubu.Spec.Vp8l.SlotExact
