import Spec.JpegLast

/-! # How many correction bits belong after a sixteen-zero token

The preceding place is at index i and the entry at i + 1.
Positions are unbounded here. The stored bytes are their residues,
including when the gap crosses the end of a byte. Each pass_zeros
step counts only the places in between. The first uncounted entry
identifies both the stop of the correction string and the carry. -/

namespace Kotsubu.Spec.Jpeg.GapCount
open LastFollowed

def step (place : Nat → Nat) (i : Nat) :=
  (jpegLastDistance {} {} (place i % 256 : Nat) (place (i + 1) % 256 : Nat) 1 0 % 256).toNat

def pass (place : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, passed => (i, passed)
  | n + 1, i, passed =>
    if passed < 16 then pass place n (i + 1) (passed + step place i) else (i, passed)

def ordered (place : Nat → Nat) (i n : Nat) :=
  ∀ j, i ≤ j → j < i + n → place j < place (j + 1) ∧ place (j + 1) ≤ place j + 256

theorem small (place : Nat → Nat) (i : Nat) : step place i < 256 := by
  unfold step
  omega

theorem gap {place : Nat → Nat} {i n} (h : ordered place i (n + 1)) :
    place i + 1 + step place i = place (i + 1) := by
  have ⟨lt, le⟩ := h i (Nat.le_refl _) (by omega)
  have same := Last.distance (place i) (place (i + 1)) 1 0 (by omega) (by omega)
  unfold step
  simp only [Int.natCast_one, Int.natCast_zero] at same
  rw [same, Int.toNat_natCast]
  omega

theorem limits (place : Nat → Nat) (n i passed : Nat) (room : passed < 272) :
    let r := pass place n i passed
    i ≤ r.1 ∧ r.1 ≤ i + n ∧ passed ≤ r.2 ∧ r.2 < 272 ∧ (r.1 = i + n ∨ 16 ≤ r.2) := by
  induction n generalizing i passed with
  | zero => simp [pass, room]
  | succ n ih =>
    dsimp only [pass]
    split
    next more =>
      have low := small place i
      have rest := ih (i + 1) (passed + step place i) (by omega)
      dsimp only at rest
      omega
    next => simp only; omega

theorem exactCount {place : Nat → Nat} {n i} (h : ordered place i n) (passed : Nat) :
    let r := pass place n i passed
    place i + r.1 + r.2 = place r.1 + i + passed ∧
      ∀ j, i ≤ j → j < r.1 → place j + i + passed < place i + j + 16 := by
  induction n generalizing i passed with
  | zero =>
    simp [pass]
    intros; omega
  | succ n ih =>
    dsimp only [pass]
    split
    next more =>
      have g := gap h
      obtain ⟨same, first⟩ := ih (i := i + 1)
        (fun j lo hi => h j (by omega) (by omega)) (passed + step place i)
      refine ⟨by omega, ?_⟩
      intro j lo hi
      by_cases start : j = i
      · subst j; omega
      · have := first j (by omega) hi
        omega
    next => simp; intros; omega

/-- When at least sixteen zeros are available, a complete run
    leaves precisely the excess for the next symbol. -/
theorem carry {place : Nat → Nat} {n i} (h : ordered place i n)
    (passed : Nat) (room : passed < 272) (enough : place i + n + 16 ≤ place (i + n) + passed) :
    let r := pass place n i passed
    16 ≤ r.2 ∧ r.2 - 16 < 256 ∧
      place i + r.1 + 16 + (r.2 - 16) = place r.1 + i + passed := by
  have ⟨_, _, _, bound, done⟩ := limits place n i passed room
  have sum := (exactCount h passed).1
  dsimp only
  rcases done with full | _
  · rw [full] at sum ⊢
    omega
  · omega

/-- info: 'Kotsubu.Spec.Jpeg.GapCount.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small

/-- info: 'Kotsubu.Spec.Jpeg.GapCount.gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gap

/-- info: 'Kotsubu.Spec.Jpeg.GapCount.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limits

/-- info: 'Kotsubu.Spec.Jpeg.GapCount.exactCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactCount

/-- info: 'Kotsubu.Spec.Jpeg.GapCount.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carry

end Kotsubu.Spec.Jpeg.GapCount
