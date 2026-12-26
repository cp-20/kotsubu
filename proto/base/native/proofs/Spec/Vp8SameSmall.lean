import Spec.Vp8ModeFollowed
import Spec.Vp8FastModes

/-! # The C program for the modes of the small squares

The program that follows the reader in `vp8-modes.h` asks one question at
a time. `Vp8ModeFollowed` is its translation. The proof first compares the
questions, the times of the loads and the answer with `nextSmall`, for any
way of reading a bool. Vp8SameModes.lean goes on with whole macroblocks. -/

namespace Kotsubu.Spec.Vp8.ModeSame

open ModeFollowed
open Places (nextSmall readSmall modeProbs Squares Coder bool edgeFits)

variable {σ : Type} (a : Any) (s : State) (read : Nat → σ → Bool × σ) (more : σ → σ) (p : Nat → Nat)

/-- Up to seven decisions. The result is absent if the tree wants an eighth. -/
def ask : Nat → Int → σ → Option (Nat × σ)
  | 0, _, _ => none
  | fuel + 1, q, x =>
    let (one, y) := read (p q.toNat) (if vp8LoadHere a s q != 0 then more x else x)
    let node := vp8SmallAnswer a s q one.toNat
    if node.question == 9 then some (node.answer.toNat, y)
    else ask fuel node.question y

def Square : Prop :=
  ∀ (x : σ), ask a s read more p 7 0 x = some (nextSmall read more p x)

-- The last leaf, with the probability numbers and loads written in order.
-- The other branch at the fourth question must leave a different trace.
private def question (p : Nat) (xs : List Nat) := (true, xs ++ [p])
private def load (xs : List Nat) := xs ++ [99]
#guard ask default default question load id 7 0 [] == some (9, [99, 0, 1, 2, 3, 99, 6, 7, 8])
#guard ask default default question load id 7 0 [] != some (9, [99, 0, 1, 2, 3, 6, 7, 8])
#guard ask default default question load id 6 0 [] == none
#guard ask default default (fun p xs => (p != 3, xs ++ [p])) load id 7 0 [] ==
  some (5, [99, 0, 1, 2, 3, 99, 4, 5])

theorem stop (n : Nat) (q : Int) (x : σ) {one : Bool} {y : σ} {v : Int}
    (h : read (p q.toNat) (if vp8LoadHere a s q != 0 then more x else x) = (one, y))
    (e : vp8SmallAnswer a s q one.toNat = ⟨9, v, 0⟩) : ask a s read more p (n + 1) q x = some (v.toNat, y) := by
  rw [ask, h]
  simp only [e, beq_self_eq_true, ite_true]

theorem on (n : Nat) (q : Int) (x : σ) {one : Bool} {y : σ} {next : Int}
    (h : read (p q.toNat) (if vp8LoadHere a s q != 0 then more x else x) = (one, y))
    (e : vp8SmallAnswer a s q one.toNat = ⟨next, 0, 0⟩) (less : next < 9) :
    ask a s read more p (n + 1) q x = ask a s read more p n next y := by
  have : (next == 9) = false := by simp; omega
  rw [ask, h]
  simp only [e, this, Bool.false_eq_true, ite_false]

theorem square : Square a s read more p := by
  intro x
  unfold nextSmall
  rcases h0 : read (p 0) (more x) with ⟨_ | _, x1⟩
  · rw [stop a s read more p 6 0 x h0 rfl]; rfl
  rw [on (next := 1) a s read more p 6 0 x h0 rfl (by decide)]
  rcases h1 : read (p 1) x1 with ⟨_ | _, x2⟩
  · rw [stop a s read more p 5 1 x1 h1 rfl]; simp [h1]
  rw [on (next := 2) a s read more p 5 1 x1 h1 rfl (by decide)]
  rcases h2 : read (p 2) x2 with ⟨_ | _, x3⟩
  · rw [stop a s read more p 4 2 x2 h2 rfl]; simp [h1, h2]
  rw [on (next := 3) a s read more p 4 2 x2 h2 rfl (by decide)]
  rcases h3 : read (p 3) x3 with ⟨_ | _, x4⟩
  · rw [on (next := 4) a s read more p 3 3 x3 h3 rfl (by decide)]
    rcases h4 : read (p 4) (more x4) with ⟨_ | _, x5⟩
    · rw [stop a s read more p 2 4 x4 h4 rfl]; simp [h1, h2, h3, h4]
    rw [on (next := 5) a s read more p 2 4 x4 h4 rfl (by decide)]
    rcases h5 : read (p 5) x5 with ⟨_ | _, x6⟩ <;> rw [stop a s read more p 1 5 x5 h5 rfl] <;> simp [h1, h2, h3, h4, h5]
  · rw [on (next := 6) a s read more p 3 3 x3 h3 rfl (by decide)]
    rcases h6 : read (p 6) (more x4) with ⟨_ | _, x5⟩
    · rw [stop a s read more p 2 6 x4 h6 rfl]; simp [h1, h2, h3, h6]
    rw [on (next := 7) a s read more p 2 6 x4 h6 rfl (by decide)]
    rcases h7 : read (p 7) x5 with ⟨_ | _, x6⟩
    · rw [stop a s read more p 1 7 x5 h7 rfl]; simp [h1, h2, h3, h6, h7]
    rw [on (next := 8) a s read more p 1 7 x5 h7 rfl (by decide)]
    rcases h8 : read (p 8) x6 with ⟨_ | _, x7⟩ <;> rw [stop a s read more p 0 8 x6 h8 rfl] <;> simp [h1, h2, h3, h6, h7, h8]

/-- info: 'Kotsubu.Spec.Vp8.ModeSame.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Vp8.ModeSame
