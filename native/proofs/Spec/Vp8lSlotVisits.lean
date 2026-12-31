import Spec.Vp8lSlotLine

/-! # Repeated tile requests on one line

The trace records the table chosen by the actual circular search.
Each miss installs the bytes fetched by the caller. The requests
can visit only part of the line, go backwards or request a key many
times before a different line starts. -/

namespace Kotsubu.Spec.Vp8l.SlotVisits
open Tiles SlotBytes SlotLine

variable {slots k : Nat} {ks xs seen : List Nat} {s t : SlotLine.State slots ks}
  {fetch source : Bank}

inductive Visits (fetch : Bank) : SlotLine.State slots ks → List Nat → SlotLine.State slots ks → Prop
  | done (s : SlotLine.State slots ks) : Visits fetch s [] s
  | step {s t : SlotLine.State slots ks} {k pos hand : Nat} {xs : List Nat} (needed : k ∈ ks)
      (chosen : SlotSearch.find s.dir k s.hand = some (pos, hand))
      (c : Choice s.dir k pos)
      (rest : Visits fetch (store s c needed hand (fetch k)) xs t) :
      Visits fetch s (k :: xs) t

theorem serve (ready : Ready s source seen) (cap : (names ks).length ≤ slots)
    (file : ∀ k ∈ ks, fetch k = source k) (requested : ∀ k ∈ xs, k ∈ ks) :
    ∃ t, Visits fetch s xs t ∧ Ready t source (xs.reverse ++ seen) := by
  induction xs generalizing s seen with
  | nil => exact ⟨s, .done s, ready⟩
  | cons k xs ih =>
    obtain ⟨needed, later⟩ := List.forall_mem_cons.mp requested
    obtain ⟨slot, hand, found, c, updated, _⟩ :=
      one ready cap needed (fetch k) (fun _ => file k needed)
    obtain ⟨t, visits, final⟩ := ih updated later
    exact ⟨t, .step needed found c visits, by simpa using final⟩

theorem after (ready : Ready t source (xs.reverse ++ seen)) (earlier : k ∈ xs) :
    t.dir.hit k ∧ t.bank (t.dir.slot k) = source k ∧
    SlotSearch.find t.dir k t.hand = some (t.dir.slot k, t.hand) ∧ charge t k = t.misses := by
  have had : k ∈ xs.reverse ++ seen := by simp [earlier]
  obtain ⟨hit, bytes, billed⟩ := SlotLine.used ready had
  exact ⟨ready.used.hit had, bytes, hit, billed⟩

theorem line {old : List Nat} {before : SlotLine.State slots old}
    (cache : correct before.dir before.bank source) (hand : before.hand < slots)
    (cap : (names ks).length ≤ slots) (file : ∀ k ∈ ks, fetch k = source k)
    (requested : ∀ k ∈ xs, k ∈ ks) :
    ∃ t, Visits fetch (clear before ks) xs t ∧ Requests slots ks t.dir t.misses ∧
      correct t.dir t.bank source ∧ t.hand < slots ∧
      ∀ k ∈ xs, t.dir.hit k ∧ t.bank (t.dir.slot k) = source k ∧ charge t k = t.misses := by
  obtain ⟨t, visits, done⟩ := serve (start (s := before) cache hand ks) cap file requested
  refine ⟨t, visits, done.path, done.data, done.hand, ?_⟩
  intro k earlier
  obtain ⟨hit, value, _, saved⟩ := after done earlier
  exact ⟨hit, value, saved⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotVisits.serve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms serve

/-- info: 'Kotsubu.Spec.Vp8l.SlotVisits.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms after

/-- info: 'Kotsubu.Spec.Vp8l.SlotVisits.line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms line

end Kotsubu.Spec.Vp8l.SlotVisits
