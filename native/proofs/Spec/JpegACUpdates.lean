import Spec.JpegACRecord

/-! # Applying the exceptional JPEG runs in order

Both first_ends and last_ends visit the records in order. For an
arbitrary slot, model the updates to its token and odd flag by a
single function. A sign is untouched. A leading end is changed at
most once, by exactly the count that blocks_of would return. -/

namespace Kotsubu.Spec.Jpeg.ACUpdates
open ACNotes ACRecord

def slot (w : Nat) := w % 2048

theorem sameSlot {s : State} (fit : s.index < 2048) : slot (word s) = s.index := by
  unfold slot word
  omega

variable {α : Type}

def visit (change : Nat → α → α) (k : Nat) (v : α) : List Nat → α
  | [] => v
  | w :: ws => visit change k (if slot w = k then change (blocks w) v else v) ws

theorem ahead (change : Nat → α → α) (k : Nat) (v : α) (s : State) (bs : List Block)
    (before : k < s.index) (fit : s.index + count bs ≤ 2048) :
    visit change k v (notes s bs) = v := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [count] at fit
    have rest : (step s b).index + count bs ≤ 2048 := by rw [index]; omega
    have later : k < (step s b).index := by rw [index]; omega
    have tail := ih _ later rest
    simp only [notes]
    split
    · rename_i yes
      simp only [issued, Nat.ne_of_gt yes.1, ↓reduceIte] at fit
      rw [visit, sameSlot (s := s) (by omega), ite_eq_right (by omega)]
      exact tail
    · exact tail

theorem skip (change : Nat → α → α) (k : Nat) (v : α) (s : State) (left right : List Block)
    (bound : (walk s left).index ≤ k) (fit : k < 2048) :
    visit change k v (notes s (left ++ right)) = visit change k v (notes (walk s left) right) := by
  induction left generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [walk] at bound ⊢
    have tail := ih (step s b) bound
    rw [position, index] at bound
    simp only [List.cons_append, notes]
    split
    · rename_i yes
      simp only [issued, Nat.ne_of_gt yes.1, ↓reduceIte] at bound
      rw [visit, sameSlot (s := s) (by omega), ite_eq_right (by omega)]
      exact tail
    · exact tail

theorem within (change : Nat → α → α) (v : α) (s : State) (b : Block) (right : List Block)
    (has : 0 < b.signs) (fit : s.index + count (b :: right) ≤ 2048)
    (d : Nat) (inside : d ≤ b.signs) :
    visit change (s.index + d) v (notes s (b :: right)) =
      if d = 0 ∧ needed s then change s.pending v else v := by
  have rest : (step s b).index + count right ≤ 2048 := by
    rw [index]; rw [count] at fit; omega
  have later : s.index + d < (step s b).index := by
    simp only [index, issued, Nat.ne_of_gt has, ↓reduceIte]
    omega
  have room : s.index < 2048 := by omega
  have atSlot := sameSlot (s := s) room
  have countEq := (fields (s := s) room).2
  cases h : needed s
  · simp only [notes, h, Bool.false_eq_true, and_false, ↓reduceIte]
    exact ahead change _ _ _ _ later rest
  · simp only [notes, has, h, and_self, ↓reduceIte, visit, atSlot, countEq, and_true]
    rw [ahead _ _ _ _ _ later rest]
    simp

theorem effect (change : Nat → α → α) (v : α) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63)
    (d : Nat) (inside : d ≤ b.signs) :
    let t := walk (beginAt run) left
    visit change (t.index + d) v (notes (beginAt run) (left ++ b :: right)) =
      if d = 0 ∧ needed t then change t.pending v else v := by
  have all := (bounds (beginAt run) _ fit).1
  rw [after, position] at all
  have zero : (beginAt run).index = 0 := rfl
  have room : (walk (beginAt run) left).index + count (b :: right) ≤ 2048 := by omega
  have low : b.signs < count (b :: right) := by
    simp only [count, issued, Nat.ne_of_gt has, ↓reduceIte]
    omega
  dsimp only
  rw [skip _ _ _ _ left _ (by omega) (by omega)]
  exact within _ _ _ _ _ has room _ inside

theorem agrees (change : Nat → α → α) (v : α) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) (small : run ≤ 32735) :
    let t := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    visit change t.index v records =
      if needed t then change (query t.index records).1 v else v := by
  have found := (lookup run left b has right few fit small).2
  have exactEnd := effect change v run left b right has few fit 0 (Nat.zero_le _)
  dsimp only at found exactEnd ⊢
  rw [found]
  simpa only [Nat.add_zero, eq_self, true_and] using exactEnd

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.sameSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sameSlot

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ahead

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms within

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effect

/-- info: 'Kotsubu.Spec.Jpeg.ACUpdates.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees

end Kotsubu.Spec.Jpeg.ACUpdates
