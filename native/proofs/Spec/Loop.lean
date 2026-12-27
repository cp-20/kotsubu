/-! # Loops of C functions

lean.mjs translates a loop to `loop`. It repeats a step up to `fuel` times. CBMC proves that each loop in C
ends, so with enough fuel this is what the C code does. A theorem about a function is for every fuel from
some number on, which means that it's true for that one, whatever it is. -/

namespace Kotsubu.Spec

def loop {σ : Type} : Nat → (σ → Bool) → (σ → σ) → σ → σ
  | 0, _, _, s => s
  | n + 1, more, step, s => if more s then loop n more step (step s) else s

/-- The value of a variable that has none yet. Nothing can be proven about it. -/
opaque unknown {α : Type} [Inhabited α] (name : String) : α

/-- What each step keeps is true at the end, and there is nothing more to do, if a number gets smaller each time. -/
theorem loop_keeps {σ : Type} {more : σ → Bool} {step : σ → σ} (I : σ → Prop) (left : σ → Nat)
    (each : ∀ s, I s → more s = true → I (step s) ∧ left (step s) < left s) :
    ∀ fuel s, I s → left s ≤ fuel → I (loop fuel more step s) ∧ more (loop fuel more step s) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro s h enough
    refine ⟨h, ?_⟩
    cases m : more s with
    | false => exact m
    | true => exact absurd (each s h m).2 (by omega)
  | succ n ih =>
    intro s h enough
    simp only [loop]
    cases m : more s with
    | false => simpa using ⟨h, m⟩
    | true =>
      have := each s h m
      simpa using ih (step s) this.1 (by omega)

end Kotsubu.Spec
