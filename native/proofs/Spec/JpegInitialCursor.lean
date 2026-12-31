import Spec.JpegInitialList

/-! # Which square contains the current initial AC slot?

The join keeps its previous square and the cumulative number
of slots through that square. Repeated lookups can stay on the
same square. Empty masks do not change the endpoint. -/

namespace Kotsubu.Spec.Jpeg.InitialCursor
open ACNotes

structure Position where
  block : Nat
  stop : Nat

def step (c : Position) (n : Nat) : Position := ⟨c.block + 1, c.stop + n⟩

def seek (i : Nat) : Position → List Nat → Position
  | c, [] => c
  | c, n :: ns => if c.stop ≤ i then seek i (step c n) ns else c

def afterBlock (left : List Block) (b : Block) : Position :=
  ⟨left.length, count left + issued b⟩

theorem joined (front back : List Block) :
    count (front ++ back) = count front + count back := by
  induction front with
  | nil => simp [count]
  | cons x xs ih => rw [List.cons_append, count, ih, count, Nat.add_assoc]

theorem current {c : Position} {i : Nat} (here : i < c.stop) (rest : List Nat) :
    seek i c rest = c := by
  cases rest with
  | nil => rfl
  | cons n ns => rw [seek, ite_eq_right (Nat.not_le.mpr here)]

theorem crossed {i : Nat} {c : Position} (bs : List Block) (rest : List Nat)
    (past : c.stop + count bs ≤ i) :
    seek i c (bs.map issued ++ rest) =
      seek i ⟨c.block + bs.length, c.stop + count bs⟩ rest := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [count] at past
    rw [List.map_cons, List.cons_append, seek, ite_eq_left (by omega), ih (c := step c (issued b)) (by
      simp only [step]
      omega)]
    simp only [step, count, List.length_cons, Nat.add_assoc]
    rw [Nat.add_comm 1 bs.length]

theorem found {c : Position} (before : List Block) (b : Block) (rest : List Nat)
    {offset : Nat} (inBlock : offset < issued b) :
    let base := c.stop + count before
    seek (base + offset) c (before.map issued ++ issued b :: rest) =
      ⟨c.block + before.length + 1, base + issued b⟩ := by
  dsimp only
  rw [crossed before _ (by omega), seek, ite_eq_left (Nat.le_add_right _ _)]
  exact current (by simp only [step]; omega) _

theorem same (left : List Block) (b : Block) (rest : List Nat) {offset : Nat}
    (inBlock : offset < issued b) :
    seek (count left + offset) (afterBlock left b) rest = afterBlock left b :=
  current (by simp only [afterBlock]; omega) _

theorem later (left : List Block) (x : Block) (between : List Block) (b : Block) (rest : List Nat)
    {offset : Nat} (inBlock : offset < issued b) :
    let prefixBlocks := left ++ x :: between
    seek (count prefixBlocks + offset) (afterBlock left x) (between.map issued ++ issued b :: rest) =
      afterBlock prefixBlocks b := by
  have next := found (c := afterBlock left x) between b rest inBlock
  dsimp only [afterBlock] at next ⊢
  rw [joined, count, List.length_append, List.length_cons]
  simp only [Nat.add_assoc] at next ⊢
  exact next

theorem initial (x : Block) (between : List Block) (b : Block) (rest : List Nat)
    {offset : Nat} (inBlock : offset < issued b) (room : ((x :: between) ++ [b]).length ≤ 32) :
    let i := count (x :: between) + offset
    let result := seek i ⟨0, issued x⟩ (between.map issued ++ issued b :: rest)
    result.block = between.length + 1 ∧ result.block < 32 ∧
      result.stop = count (x :: between) + issued b ∧ i < result.stop := by
  have hit : seek (count (x :: between) + offset) ⟨0, issued x⟩ (between.map issued ++ issued b :: rest) =
      ⟨between.length + 1, count (x :: between) + issued b⟩ := by
    simpa only [List.nil_append, afterBlock, count, List.length_nil, Nat.zero_add, List.length_cons]
      using later [] x between b rest inBlock
  simp only [List.length_append, List.length_cons, List.length_nil] at room
  dsimp only
  rw [hit]
  exact ⟨rfl, by change between.length + 1 < 32; omega, rfl, by change count (x :: between) + offset < count (x :: between) + issued b; omega⟩
/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.joined' depends on axioms: [propext] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.current' does not depend on any axioms -/
#guard_msgs in #print axioms current

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.crossed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossed

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

/-- info: 'Kotsubu.Spec.Jpeg.InitialCursor.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

end Kotsubu.Spec.Jpeg.InitialCursor
