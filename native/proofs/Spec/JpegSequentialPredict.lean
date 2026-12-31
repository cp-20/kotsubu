import Spec.JpegSequentialBytes

/-! # Keeping the three DC predictors separate

The two color components use one pair of tables, but each has its
own predictor. A row can end after any block. The next row picks
up the most recent mean of each component, including one last
updated before the start of the row. -/

namespace Kotsubu.Spec.Jpeg.SequentialPredict
open SequentialBlock

structure Block where
  channel : Nat
  q : Nat → Int
  raw : List Nat

abbrev State := Nat → Int

def Block.side (b : Block) : Nat := if b.channel = 0 then 0 else 1

def advance (p : State) (b : Block) : State :=
  fun i => if i = b.channel then b.q 0 else p i

def last (p : State) (xs : List Block) := xs.foldl advance p

def Block.words (m : Nat) (p : State) (b : Block) :=
  SquareBytes.words m b.side (p b.channel) b.q

def inputs (m : Nat) (p : State) : List Block → List HeaderNames.Input
  | [] => []
  | b :: bs => b.words m p ++ inputs m (advance p b) bs

def follows (p : State) : List Block → Prop
  | [] => True
  | b :: bs => Dense.valid b.q ∧ SequentialBytes.Observed b.side (p b.channel) b.q b.raw ∧
      follows (advance p b) bs

def within (p : State) := ∀ i, range (p i)

variable {s : HeaderNames.Scan} {p : State} {b : Block} {xs ys : List Block}

theorem zero : within (fun _ => 0) := fun _ => (by unfold range; decide : range 0)

theorem component (b : Block) :
    b.side < 2 ∧ (b.side = 0 ↔ b.channel = 0) := by
  unfold Block.side
  split <;> simp_all

theorem initial (p : State) (i : Nat) (missing : ∀ b ∈ xs, b.channel ≠ i) :
    last p xs i = p i := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    change last (advance p b) bs i = p i
    rw [ih _ (fun t h => missing t (List.mem_cons_of_mem _ h)), advance,
      ite_eq_right (Ne.symm (missing b (by simp)))]

theorem recent (p : State) (xs : List Block) (b : Block)
    (missing : ∀ t ∈ ys, t.channel ≠ b.channel) :
    last p (xs ++ b :: ys) b.channel = b.q 0 := by
  rw [last, List.foldl_append, List.foldl_cons]
  rw [← last, initial _ _ missing, advance, ite_eq_left rfl]

theorem carried (p : State) (xs ys : List Block) :
    last p (xs ++ ys) = last (last p xs) ys := by
  exact List.foldl_append

theorem step (old : within p) (ok : Dense.valid b.q) : within (advance p b) := by
  intro i
  unfold advance
  split
  · exact ok.1
  · exact old i

theorem endState (old : within p) (seen : follows p xs) : within (last p xs) := by
  induction xs generalizing p with
  | nil => exact old
  | cons b bs ih => exact ih (step old seen.1) seen.2.2

theorem split (m : Nat) (p : State) (xs ys : List Block) :
    inputs m p (xs ++ ys) = inputs m p xs ++ inputs m (last p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, inputs, inputs, ih, List.append_assoc]
    rfl

theorem both : follows p (xs ++ ys) ↔ follows p xs ∧ follows (last p xs) ys := by
  induction xs generalizing p with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons b bs ih =>
    rw [List.cons_append, follows, follows, ih]
    exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h =>
      ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩

theorem fits (mode : s.mode = 3) (old : within p) (seen : follows p xs) :
    Events.fits s.mode (inputs s.mode p xs) := by
  induction xs generalizing p with
  | nil => intro t ht; contradiction
  | cons b bs ih =>
    exact Events.append (SequentialBytes.fits mode (component b).1 (old b.channel) seen.1)
      (ih (step old seen.1) seen.2.2)

theorem raw (mode : s.mode = 3) (seen : follows p xs) :
    (inputs s.mode p xs).map (TokenBuffer.value s.mode) = xs.flatMap Block.raw := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    rw [inputs, List.map_append, Block.words, SequentialBytes.tokens mode seen.2.1,
      ih seen.2.2, List.flatMap_cons]
/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.zero' does not depend on any axioms -/
#guard_msgs in #print axioms zero

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.component' depends on axioms: [propext] -/
#guard_msgs in #print axioms component

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.initial' depends on axioms: [propext] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.recent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms recent

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.carried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms carried

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.step' does not depend on any axioms -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.endState' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms endState

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.split' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.both' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.SequentialPredict.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw

end Kotsubu.Spec.Jpeg.SequentialPredict
