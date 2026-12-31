import Spec.JpegACChange

/-! # Which refinement token belongs to an entry

The sparse list contains ends and nonzero levels. Only an end
or a new sign takes a token. Its index is the population of all
earlier bits, including those in other words. Within a word,
entry_with discards the low bits in order. -/

namespace Kotsubu.Spec.Jpeg.ACRank

abbrev Mask := Nat → Bool

def token : ACChange.Cell → Bool
  | .blank | .first _ => true
  | .old _ _ => false

theorem marked (p : Bool) (low n : Nat) :
    token (ACChange.choose p low n) = true ↔ n < 2 := by
  unfold ACChange.choose
  split
  · simp [*, token]
  split
  · simp [*, token]
  · simp [token]; omega

def rank (own : Mask) : Nat → Nat
  | 0 => 0
  | i + 1 => rank own i + (own i).toNat

theorem initial (own : Mask) : rank own 0 = 0 := rfl

def population (own : Mask) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => population own start n + (own (start + n)).toNat

theorem portions (own : Mask) (start n : Nat) :
    rank own (start + n) = rank own start + population own start n := by
  induction n with
  | zero => simp [population]
  | succ n ih => rw [← Nat.add_assoc, rank, ih, population, Nat.add_assoc]

theorem sorted {own : Mask} {i j : Nat} (le : i ≤ j) : rank own i ≤ rank own j := by
  have h := portions own i (j - i)
  rw [Nat.add_sub_of_le le] at h
  omega

theorem different {own : Mask} {i j : Nat} (set : own i = true) (lt : i < j) :
    rank own i < rank own j := by
  have h := sorted (own := own) (i := i + 1) (j := j) lt
  rw [rank, set] at h
  simp only [Bool.toNat_true] at h
  omega

theorem unique {own : Mask} {i j : Nat} (x : own i = true) (y : own j = true)
    (same : rank own i = rank own j) : i = j := by
  by_cases lt : i < j
  · have := different x lt
    omega
  by_cases gt : j < i
  · have := different y gt
    omega
  omega

/-- Skip an unset bit without consuming any of the rank.
    Only a set bit of rank zero ends a successful search. -/
def select (own : Mask) : Nat → Nat → Nat → Nat
  | 0, start, _ => start
  | n + 1, start, k =>
    if own start then
      if k = 0 then start else select own n (start + 1) (k - 1)
    else select own n (start + 1) k

theorem found (own : Mask) (n start k : Nat) (hit : rank own start + k < rank own (start + n)) :
    let i := select own n start k
    start ≤ i ∧ i < start + n ∧ own i = true ∧ rank own i = rank own start + k := by
  induction n generalizing start k with
  | zero => simp only [Nat.add_zero] at hit; omega
  | succ n ih =>
    dsimp only [select]
    have endAt : start + 1 + n = start + (n + 1) := by omega
    cases bit : own start with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have step : rank own (start + 1) = rank own start := by simp [rank, bit]
      obtain ⟨lo, hi, yes, position⟩ := ih (start + 1) k (by rw [endAt, step]; exact hit)
      exact ⟨by omega, by omega, yes, by omega⟩
    | true =>
      simp only [↓reduceIte]
      split
      next zero => simp [zero, bit]
      next later =>
        have step : rank own (start + 1) = rank own start + 1 := by simp [rank, bit]
        obtain ⟨lo, hi, yes, position⟩ := ih (start + 1) (k - 1) (by rw [endAt, step]; omega)
        exact ⟨by omega, by omega, yes, by omega⟩

theorem inverse {own : Mask} {i n start : Nat} (yes : own i = true)
    (lo : start ≤ i) (hi : i < start + n) :
    select own n start (rank own i - rank own start) = i := by
  have before := sorted (own := own) lo
  have later := different yes hi
  obtain ⟨_, _, set, value⟩ := found own n start (rank own i - rank own start) (by omega)
  exact unique set yes (by omega)

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms marked

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.initial' does not depend on any axioms -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.portions' depends on axioms: [propext] -/
#guard_msgs in #print axioms portions

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sorted

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.different' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms different

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Kotsubu.Spec.Jpeg.ACRank.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inverse

end Kotsubu.Spec.Jpeg.ACRank
