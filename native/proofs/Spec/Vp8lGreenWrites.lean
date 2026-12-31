import Spec.Vp8lGreenOutput

/-! # Overlapping stores of green hits

The loop always stores three bytes but advances by one, two
or three. Later writes may replace padding from an earlier
one. Two spare bytes at the end suffice throughout the run. -/

namespace Kotsubu.Spec.Vp8l.GreenWrites
open Cache GreenCache GreenLookup GreenOutput

structure Look where
  tag : Nat
  value : Nat

def advance (l : Look) := count l.tag
def store (cache : Slots) (l : Look) (out : List Nat) :=
  bytes cache l.value ++ out.drop 3

def run (cache : Slots) : List Look → List Nat → List Nat
  | [], out => out
  | l :: ls, out =>
    let after := store cache l out
    after.take (advance l) ++ run cache ls (after.drop (advance l))

inductive Calls (c : Coding) (cache : Slots) : List Look → List Nat → Prop where
  | nil : Calls c cache [] []
  | cons {ks v n ls rest} : Packed ks v → n < 16 → available cache v →
      (∀ i ∈ ks, i < cacheSize c.cacheBits) → Calls c cache ls rest →
      Calls c cache (⟨entry ks.length n, v⟩ :: ls) (ks ++ rest)

variable {fixed v n : Nat} {cache : Slots} {c : Coding} {d : Decoded}
  {ks : List Nat} {ls : List Look}

theorem length (p : Packed ks v) : 1 ≤ ks.length ∧ ks.length ≤ 3 := by
  cases p <;> simp

theorem advanceBy (ks : List Nat) (small : n < 16) (v : Nat) :
    advance ⟨entry ks.length n, v⟩ = ks.length := (GreenLookup.tag _ _ small).1

theorem suffix (cache : Slots) (l : Look) (out : List Nat) {k : Nat} (far : 3 ≤ k) :
    (store cache l out).drop k = out.drop k := by
  rw [store, List.drop_append, room, List.drop_eq_nil_of_le (by rw [room]; exact far),
    List.nil_append, List.drop_drop, Nat.add_sub_of_le far]

theorem written (calls : Calls c cache ls ks)
    (fit : GreenCache.Fits fixed c.cacheBits cache) (stored : Stores c d cache)
    (out : List Nat) (space : ks.length + 2 ≤ out.length) :
    ∃ left, run cache ls out = (run cache ls out).take ks.length ++ left ∧
      ((run cache ls out).take ks.length).map (restore fixed) = colors d ks ∧
      left.length = out.length - ks.length ∧ left.drop 2 = out.drop (ks.length + 2) := by
  induction calls generalizing out with
  | nil => exact ⟨out, rfl, rfl, by simp, rfl⟩
  | @cons ks v n ls rest p small ready limit calls ih =>
    let l : Look := ⟨entry ks.length n, v⟩
    let after := store cache l out
    obtain ⟨low, high⟩ := length p
    rw [List.length_append] at space
    have same : after.length = out.length := by
      rw [show after = bytes cache v ++ out.drop 3 from rfl, List.length_append, room, List.length_drop]
      omega
    obtain ⟨left, eq, got, remaining, beyond⟩ := ih (after.drop ks.length)
      (by rw [List.length_drop, same]; omega)
    let earlier := after.take ks.length
    let more := (run cache ls (after.drop ks.length)).take rest.length
    have first : earlier.length = ks.length := by
      rw [show earlier = after.take ks.length from rfl, List.length_take, same, Nat.min_eq_left (by omega)]
    have piece : earlier.map (restore fixed) = colors d ks := by
      have ok : ks.length ≤ (bytes cache v).length := by rw [room]; exact high
      have extracted := result p small ready limit fit stored
      rw [restoreAt, (GreenLookup.tag _ _ small).1] at extracted
      rw [show earlier = (bytes cache v ++ out.drop 3).take ks.length from rfl,
        List.take_append_of_le_length ok]
      exact extracted
    have moreLen : more.length = rest.length := by
      have size := congrArg List.length got
      simpa [colors, more] using size
    have formed : run cache (l :: ls) out = (earlier ++ more) ++ left := by
      rw [run, show advance l = ks.length from advanceBy _ small v]
      change earlier ++ run cache ls (after.drop ks.length) = _
      rw [eq, List.append_assoc]
    have resultLen : (earlier ++ more).length = (ks ++ rest).length := by
      rw [List.length_append, first, moreLen, List.length_append]
    have pre : (run cache (l :: ls) out).take (ks ++ rest).length = earlier ++ more := by
      rw [formed, ← resultLen, List.take_left]
    refine ⟨left, ?_, ?_, ?_, ?_⟩
    · rw [pre]; exact formed
    · rw [pre, List.map_append, piece]
      change colors d ks ++ more.map (restore fixed) = _
      rw [show more.map (restore fixed) = colors d rest from got]
      exact (List.map_append ..).symm
    · rw [remaining, List.length_drop, same, List.length_append]; omega
    · rw [beyond, List.drop_drop, List.length_append, Nat.add_assoc]
      exact suffix cache l out (by omega)
/-- info: 'Kotsubu.Spec.Vp8l.GreenWrites.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Vp8l.GreenWrites.advanceBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms advanceBy

/-- info: 'Kotsubu.Spec.Vp8l.GreenWrites.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Vp8l.GreenWrites.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

end Kotsubu.Spec.Vp8l.GreenWrites
