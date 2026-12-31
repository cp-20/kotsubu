import Spec.JpegKinds

/-! # Which JPEG kinds get slots

One scan can be counted in many batches, using a counter of 32
bits for each kind. The last occurrence and the increase come
from the loop that handles the batch. The slot claim only needs
presence, and does not depend on the order of the batches. -/

namespace Kotsubu.Spec.Jpeg.Tally
open KindsFollowed

abbrev Counts := Nat → Nat

/-- The unsigned difference of a pair of frequencies. -/
def delta (x y : Nat) := (y + 2 ^ 32 - x) % 2 ^ 32

/-- TALLY_CHECK for any kind. The inspected token can be chosen
    independently of the kind. A position of -1 indicates absence. -/
def counted (before after : Counts) (batch : List Nat) : Prop :=
  ∀ k, k < 512 → after k < 2 ^ 32 ∧ ∃ last : Int,
    -1 ≤ last ∧ last < batch.length ∧ delta (before k) (after k) ≤ batch.length ∧
    (if last = -1 then delta (before k) (after k) = 0
      else delta (before k) (after k) ≠ 0 ∧ batch[last.toNat]? = some k) ∧
    ∀ i : Nat, batch[i]? = some k → last ≥ i

/-- The increase cannot wrap the counter when the number of
    tokens in this batch fits the remaining room. -/
theorem step {before after : Counts} {batch : List Nat} (observed : counted before after batch)
    (k : Nat) (small : k < 512) (room : before k + batch.length < 2 ^ 32) :
    before k ≤ after k ∧ after k ≤ before k + batch.length ∧
    (after k ≠ 0 ↔ before k ≠ 0 ∨ k ∈ batch) := by
  obtain ⟨bound, last, low, _, added, witness, seen⟩ := observed k small
  have sum : before k + delta (before k) (after k) = after k := by
    unfold delta at added ⊢
    omega
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro used
    by_cases prior : before k = 0
    · right
      split at witness
      · omega
      · exact List.mem_iff_getElem?.mpr ⟨_, witness.2⟩
    · exact Or.inl prior
  · rintro (prior | present)
    · omega
    · obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp present
      have := seen i here
      split at witness <;> omega

/-- Link the lists in order. The empty scan starts with all
    counts equal to zero. -/
inductive Batches : List Nat → Counts → Prop where
  | empty : Batches [] (fun _ => 0)
  | add {earlier batch before after} :
      Batches earlier before → counted before after batch → Batches (earlier ++ batch) after

theorem present {ks count} (seen : Batches ks count) (length : ks.length < 2 ^ 32)
    (k : Nat) (small : k < 512) : count k ≤ ks.length ∧ (count k ≠ 0 ↔ k ∈ ks) := by
  induction seen with
  | empty => simp
  | @add earlier batch before after prev next ih =>
    rw [List.length_append] at length ⊢
    obtain ⟨bounded, used⟩ := ih (by omega)
    obtain ⟨_, inc, found⟩ := step next k small (by omega)
    rw [List.mem_append, found, used]
    exact ⟨by omega, Iff.rfl⟩

/-- Each token belongs to exactly one slot. Conversely, every
    listed slot is needed for some token of this scan. -/
theorem registered {ks count scan n kind value}
    (seen : Batches ks count) (length : ks.length < 2 ^ 32)
    (listed : Kinds.enumerated scan n count kind value) :
    (∀ k, k < 512 → k ∈ ks → ∃ i, i < n ∧ kind i = k ∧ Kinds.says scan k (value i) ∧
      ∀ j, j < n → kind j = k → j = i) ∧
    (∀ i, i < n → kind i ∈ ks) := by
  constructor
  · intro k small used
    exact (Kinds.lookup listed k small).1 ((present seen length k small).2.mpr used)
  · intro i inside
    obtain ⟨small, used, _⟩ := Kinds.used listed i inside
    exact (present seen length _ small).2.mp (Nat.ne_of_gt used)

/-- info: 'Kotsubu.Spec.Jpeg.Tally.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.Tally.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms present

/-- info: 'Kotsubu.Spec.Jpeg.Tally.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms registered

end Kotsubu.Spec.Jpeg.Tally
