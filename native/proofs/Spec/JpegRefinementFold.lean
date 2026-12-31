import Spec.JpegACTailWords

/-! # The correction bits since the final owned entry

Read the level list left to right. Each end or sign resets the
outstanding string. An old level adds just its correction bit.
This gives the same suffix as selecting the last owned entry
through the population counts and reading the following bits. -/

namespace Kotsubu.Spec.Jpeg.RefinementFold
open ACChange ACRank ACWindow ACTail

def push (bs : List Bool) (c : Cell) :=
  if token c then [] else bs ++ [bit c]

def pending (cs : List Cell) (bs : List Bool) := cs.foldl push bs

def owned (cs : List Cell) := (cs.filter token).length

def levels (xs : Nat → Cell) (n : Nat) := (List.range n).map xs

def placed (xs : Nat → Cell) (cs : List Cell) :=
  ∀ i c, cs[i]? = some c → xs i = c

variable {xs : Nat → Cell} {cs : List Cell} {n : Nat}

theorem beginning (small : n + 1 ≤ 2048) (here : flags xs n = true) :
    first (flags xs) (n + 1) = n + 1 := by
  apply Eq.symm
  exact (suffix small _).mpr ⟨Nat.le_refl _, .inr here, fun _ a b => by omega⟩

theorem continued (small : n + 1 ≤ 2048) (here : flags xs n = false) :
    first (flags xs) (n + 1) = first (flags xs) n := by
  have room : n ≤ 2048 := by omega
  obtain ⟨bound, _, prev⟩ := last (own := flags xs) room
  apply Eq.symm
  refine (suffix small _).mpr ⟨by omega, prev, ?_⟩
  intro i low high
  by_cases stop : i = n
  · exact stop.symm ▸ here
  · exact clear room low (by omega)

theorem next (xs : Nat → Cell) (small : n + 1 ≤ 2048) :
    ACTailWords.corrections xs (n + 1) = push (ACTailWords.corrections xs n) (xs n) := by
  unfold ACTailWords.corrections push
  cases h : flags xs n with
  | true =>
    rw [beginning small h]
    change token (xs n) = true at h
    simp [h, raw]
  | false =>
    rw [continued small h]
    have enough := (last (own := flags xs) (n := n) (by omega)).1
    change token (xs n) = false at h
    dsimp only
    rw [Nat.succ_sub enough, raw, Nat.add_sub_of_le enough, h]
    rfl

theorem represented (h : placed xs cs) : levels xs cs.length = cs := by
  unfold levels
  apply List.ext_getElem (by simp)
  intro i _ lt
  rw [List.getElem_map, List.getElem_range]
  exact h i _ (List.getElem?_eq_getElem lt)

theorem prefixValues (xs : Nat → Cell) (small : n ≤ 2048) :
    rank (flags xs) n = owned (levels xs n) ∧
      ACTailWords.corrections xs n = pending (levels xs n) [] := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨count, bits⟩ := ih (by omega)
    rw [rank, count, next xs small, bits, show levels xs (n + 1) = levels xs n ++ [xs n] by
      simp [levels, List.range_succ]]
    refine ⟨?_, by simp [pending]⟩
    cases h : token (xs n) <;> simp [owned, flags, h]

theorem values (h : placed xs cs) (small : cs.length ≤ 2048) :
    rank (flags xs) cs.length = owned cs ∧
      ACTailWords.corrections xs cs.length = pending cs [] := by
  have eq := prefixValues xs small
  rw [represented h] at eq
  exact eq
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.beginning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beginning

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continued

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms represented

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.prefixValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefixValues

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFold.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values

end Kotsubu.Spec.Jpeg.RefinementFold
