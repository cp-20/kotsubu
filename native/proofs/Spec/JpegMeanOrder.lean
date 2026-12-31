import Spec.JpegMeanScan

/-! # Previous means inside one color MCU

A later brightness block in a two-by-two group follows the
preceding brightness block of that group. The other positions
use their own component's incoming mean. The last three values
to keep for the next group have consecutive item numbers. -/

namespace Kotsubu.Spec.Jpeg.MeanOrder
open SequentialPredict SequentialOrder SequentialStrip MeanList

def prior (p : State) (r : Source) (per w x y i : Nat) :=
  if 0 < i ∧ i < per * per then r.levels y (offset per w x (i - 1)) 0 else p (channel per i)

def after (r : Source) (per w x y c : Nat) :=
  r.levels y (offset per w x (per * per - 1 + c)) 0

variable {per x y w i c : Nat} {r : Source} {p : State}

theorem previous (p : State) (r : Source) (size : per = 1 ∨ per = 2)
    (w x y : Nat) (inside : i < per * per + 2) :
    last p ((emit r per w (x, y)).take i) (channel per i) = prior p r per w x y i := by
  rcases size with rfl | rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem saved (p : State) (r : Source) (size : per = 1 ∨ per = 2)
    (w x y : Nat) (part : c < 3) :
    last p (emit r per w (x, y)) c = after r per w x y c := by
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases size with rfl | rfl <;> rcases this with rfl | rfl | rfl <;> rfl

theorem positions (p : State) (xs : List Block) :
    checked p xs ↔ ∀ i b, xs[i]? = some b → recorded (last p (xs.take i)) b := by
  induction xs generalizing p with
  | nil => simp [checked]
  | cons b xs ih =>
    rw [checked, ih]
    constructor
    · rintro ⟨first, rest⟩ i x here
      cases i with
      | zero =>
        obtain rfl : b = x := Option.some.inj here
        exact first
      | succ i => exact rest i x here
    · intro h
      exact ⟨h 0 b rfl, fun i x here => h (i + 1) x here⟩

def field (p : State) (r : Source) (per w x y i : Nat) :=
  let a := offset per w x i
  let side := if channel per i = 0 then 0 else 1
  let now := r.levels y a 0
  SequentialBlock.range now ∧ ∃ t, r.raw y a = [t] ∧
    MeanField.Says side t (now - prior p r per w x y i)

theorem group (size : per = 1 ∨ per = 2) (seen : ∀ i, i < per * per + 2 → field p r per w x y i) :
    checked p (emit r per w (x, y)) := by
  apply (positions _ _).mpr
  intro i b here
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp here
  have bound : i < per * per + 2 := by simpa [emit] using inside
  rw [emit, List.getElem?_map, List.getElem?_range bound] at here
  obtain rfl : sourceBlock r per w x y i = b := Option.some.inj here
  unfold recorded
  dsimp only [sourceBlock]
  rw [previous p r size w x y bound]
  exact seen i bound
/-- info: 'Kotsubu.Spec.Jpeg.MeanOrder.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms previous

/-- info: 'Kotsubu.Spec.Jpeg.MeanOrder.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saved

/-- info: 'Kotsubu.Spec.Jpeg.MeanOrder.positions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positions

/-- info: 'Kotsubu.Spec.Jpeg.MeanOrder.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group

end Kotsubu.Spec.Jpeg.MeanOrder
