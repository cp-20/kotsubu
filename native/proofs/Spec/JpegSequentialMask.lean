import Spec.JpegSequentialWords
import Spec.JpegDense

/-! # Every occupied AC position determines one interval

The mask includes a sentinel at zero. Its highest set bit precedes
the end of the block. At each other set bit the writer reports the
previous set bit, with none in between. These local facts suffice
to order all observed words, including those of an empty block. -/

namespace Kotsubu.Spec.Jpeg.SequentialMask
open Sparse Dense SequentialWords

def adjacent (q : Nat → Int) (p i : Nat) :=
  p < i ∧ (p = 0 ∨ q p ≠ 0) ∧ ∀ j, p < j → j < i → q j = 0

variable {q : Nat → Int} {p r i k n : Nat}

theorem unique (a : adjacent q p i) (b : adjacent q r i) : p = r := by
  have earlier {x y : Nat} (h : adjacent q x i) (g : adjacent q y i) (lt : x < y) : False := by
    have occupied := g.2.1.resolve_left (by omega)
    exact occupied (h.2.2 y lt g.1)
  exact Nat.le_antisymm (Nat.le_of_not_gt (earlier b a)) (Nat.le_of_not_gt (earlier a b))

theorem vacant (a : adjacent q p k) (zero : q k = 0) : adjacent q p (k + 1) := by
  refine ⟨by have := a.1; omega, a.2.1, ?_⟩
  intro j lt hi
  by_cases last : j = k
  · subst j; exact zero
  · exact a.2.2 j lt (by omega)

theorem occupied (live : q k ≠ 0) : adjacent q k (k + 1) :=
  ⟨by omega, .inr live, by intro j lo hi; omega⟩

def observed (q : Nat → Int) (t : List Nat) (e : Nat → Nat) (side : Nat) :=
  ∀ i, 1 ≤ i → i < 64 → q i ≠ 0 →
    ∃ prev, adjacent q prev i ∧ e prev < e i ∧
      ∃ a b, CheckedAC.Interval 7 side (i - prev - 1) a b (q i) (slice t (e prev) (e i))

variable {t : List Nat} {e : Nat → Nat} {side : Nat}

theorem walk (seen : observed q t e side) (atPrev : adjacent q p k) (all : k + n = 64) :
    regions t e side (p + 1) (collect q k n) ∧
    adjacent q (endAt (p + 1) (collect q k n) - 1) 64 := by
  induction n generalizing k p with
  | zero =>
    rw [Nat.add_zero] at all
    subst k
    simp only [collect, endAt, Nat.add_sub_cancel]
    exact ⟨trivial, atPrev⟩
  | succ n ih =>
    rw [collect]
    dsimp only
    split
    next zero => exact ih (vacant atPrev zero) (by omega)
    next live =>
      obtain ⟨prev, a, lt, x, y, record⟩ := seen k (by have := atPrev.1; omega) (by omega) live
      have eq := unique a atPrev
      subst prev
      have tail := ih (occupied live) (by omega)
      rw [regions, endAt, Nat.add_sub_cancel]
      exact ⟨⟨⟨lt, x, y, by rw [← Nat.sub_sub]; exact record⟩, tail.1⟩, tail.2⟩

theorem block (seen : observed q t e side) (endPos : adjacent q r 64)
    (last : Final t e side (r + 1)) :
    t = (Trailing.tokens 3 side 1 63 1 (collect q 1 63)).map (TokenBuffer.value 3) := by
  have start : adjacent q 0 1 := ⟨by decide, .inl rfl, by intro j lo hi; omega⟩
  obtain ⟨ordered, finalPos⟩ := walk (n := 63) seen start rfl
  have same := unique finalPos endPos
  have positive : 0 < endAt 1 (collect q 1 63) := by
    have aux (cursor : Nat) (xs : Levels) (h : 0 < cursor) : 0 < endAt cursor xs := by
      induction xs generalizing cursor with
      | nil => exact h
      | cons item xs ih =>
        obtain ⟨j, v⟩ := item
        exact ih (j + 1) (by omega)
    exact aux 1 _ (by decide)
  change endAt 1 (collect q 1 63) - 1 = r at same
  rw [show r + 1 = endAt 1 (collect q 1 63) by omega] at last
  exact finish last ordered
/-- info: 'Kotsubu.Spec.Jpeg.SequentialMask.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.SequentialMask.vacant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vacant

/-- info: 'Kotsubu.Spec.Jpeg.SequentialMask.occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occupied

/-- info: 'Kotsubu.Spec.Jpeg.SequentialMask.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk

/-- info: 'Kotsubu.Spec.Jpeg.SequentialMask.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block

end Kotsubu.Spec.Jpeg.SequentialMask
