import Spec.Vp8HeaderFollowed
import Spec.Vp8SmallModes

/-! # Two programs that read the same numbers

The program in C that follows the reader of a VP8 header (native/proofs/memory/vp8-header.h) says after each number which one it
wants next: its bits, and whether it has a sign. CBMC proves that the reader takes just these. Those in Vp8HeaderPlaces.lean read
their numbers one after the other. `Follows` says that both read the same ones, and what the program in C knows then. -/

namespace Kotsubu.Spec.Vp8.HeaderSame

open HeaderFollowed
open Places (Coder bool extra decision nextBits nextSigned)

/-- A part of the program in C -/
structure Part where
  signed : State → Bool
  bits : State → Nat
  answer : State → Int → State
  over : State → Prop

def number (data : File) (signed : Bool) (bits : Nat) (c : Coder) : Int × Coder :=
  if signed then nextSigned data bits c else ((nextBits data bits c).1, (nextBits data bits c).2)

/-- After any number of numbers. It wants no more when a part is over. -/
inductive Runs (m : Part) (data : File) : State × Coder → State × Coder → Prop
  | here {x} : Runs m data x x
  | next {x y} : ¬m.over x.1 →
      Runs m data (m.answer x.1 (number data (m.signed x.1) (m.bits x.1) x.2).1, (number data (m.signed x.1) (m.bits x.1) x.2).2) y → Runs m data x y

variable {m : Part} {data : File} {α β : Type}

theorem Runs.trans {x y z : State × Coder} (a : Runs m data x y) (b : Runs m data y z) : Runs m data x z := by
  induction a with
  | here => exact b
  | next on _ ih => exact .next on (ih b)

/-- What no number changes -/
theorem Runs.keeps {γ : Type} {f : State → γ} (h : ∀ s v, f (m.answer s v) = f s) {x y : State × Coder} (a : Runs m data x y) : f y.1 = f x.1 := by
  induction a with
  | here => rfl
  | next _ _ ih => exact ih.trans (h _ _)

/-- If the program in C knows `before`, and the one in Lean reads with p, then both get to the same place, where the first one knows `after`. -/
def Follows (m : Part) (data : File) (before : State → Prop) (p : StateM Coder α) (after : α → State → Prop) : Prop :=
  ∀ s c, before s → ∃ t, Runs m data (s, c) (t, (p c).2) ∧ after (p c).1 t

namespace Follows

variable {before : State → Prop} {after : α → State → Prop}

theorem result {x : α} (h : ∀ s, before s → after x s) : Follows m data before (pure x) after :=
  fun s _ ok => ⟨s, .here, h s ok⟩

theorem bind {p : StateM Coder α} {k : α → StateM Coder β} {last : β → State → Prop}
    (a : Follows m data before p after) (b : ∀ v, Follows m data (after v) (k v) last) : Follows m data before (p >>= k) last := by
  intro s c ok
  obtain ⟨t, r1, h1⟩ := a s c ok
  obtain ⟨u, r2, h2⟩ := b (p c).1 t (p c).2 h1
  exact ⟨u, r1.trans r2, h2⟩

theorem weaken {p : StateM Coder α} {first : State → Prop} {last : α → State → Prop} (a : Follows m data before p after)
    (stronger : ∀ s, first s → before s) (weaker : ∀ v s, after v s → last v s) : Follows m data first p last := by
  intro s c ok
  obtain ⟨t, r, h⟩ := a s c (stronger s ok)
  exact ⟨t, r, weaker _ _ h⟩

theorem extra_less (data : File) (ps : List Nat) : ∀ (v : Nat) (c : Coder), (extra data ps v c).1 < (v + 1) * 2 ^ ps.length := by
  induction ps with
  | nil => intro v c; simp [extra]
  | cons p ps ih =>
    intro v c
    have h := ih (2 * v + (bool data p c).1.toNat) (bool data p c).2
    have b : (bool data p c).1.toNat ≤ 1 := by cases (bool data p c).1 <;> decide
    have mono : (2 * v + (bool data p c).1.toNat + 1) * 2 ^ ps.length ≤ (2 * (v + 1)) * 2 ^ ps.length := Nat.mul_le_mul_right _ (by omega)
    have e : (v + 1) * 2 ^ (p :: ps).length = (2 * (v + 1)) * 2 ^ ps.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
    rw [e]
    exact Nat.lt_of_lt_of_le h mono

theorem bits_less (data : File) (n : Nat) (c : Coder) : (nextBits data n c).1 < 2 ^ n := by
  have h := extra_less data (.replicate n 128) 0 c
  simpa [nextBits] using h

theorem bits {after : Nat → State → Prop} (n : Nat)
    (h : ∀ s, before s → ¬m.over s ∧ m.signed s = false ∧ m.bits s = n ∧ ∀ v, v < 2 ^ n → after v (m.answer s v)) :
    Follows m data before (nextBits data n) after := by
  intro s c ok
  obtain ⟨on, sign, size, all⟩ := h s ok
  have e : number data (m.signed s) (m.bits s) c = (((nextBits data n c).1 : Int), (nextBits data n c).2) := by simp [number, sign, size]
  have r : Runs m data (s, c) (m.answer s (number data (m.signed s) (m.bits s) c).1, (number data (m.signed s) (m.bits s) c).2) := .next on .here
  rw [e] at r
  exact ⟨_, r, all _ (bits_less data n c)⟩

theorem delta {after : Int → State → Prop} (n : Nat)
    (h : ∀ s, before s → ¬m.over s ∧ m.signed s = true ∧ m.bits s = n ∧ ∀ v, after v (m.answer s v)) :
    Follows m data before (nextSigned data n) after := by
  intro s c ok
  obtain ⟨on, sign, size, all⟩ := h s ok
  have e : number data (m.signed s) (m.bits s) c = nextSigned data n c := by simp [number, sign, size]
  have r : Runs m data (s, c) (m.answer s (number data (m.signed s) (m.bits s) c).1, (number data (m.signed s) (m.bits s) c).2) := .next on .here
  rw [e] at r
  exact ⟨_, r, all _⟩

/-- A fact that doesn't depend on the state -/
theorem given {P : Prop} {p : StateM Coder α} (h : P → Follows m data before p after) : Follows m data (fun s => P ∧ before s) p after :=
  fun s c ok => h ok.1 s c ok.2

/-- One fair bool is a number with one bit. -/
theorem flag {after : Bool → State → Prop}
    (h : ∀ s, before s → ¬m.over s ∧ m.signed s = false ∧ m.bits s = 1 ∧ ∀ b : Bool, after b (m.answer s b.toNat)) :
    Follows m data before (decision data 128) after := by
  intro s c ok
  obtain ⟨on, sign, size, all⟩ := h s ok
  have one : nextBits data 1 c = ((bool data 128 c).1.toNat, (bool data 128 c).2) := by
    show extra data [128] 0 c = _
    simp [extra]
  have e : number data (m.signed s) (m.bits s) c = (((bool data 128 c).1.toNat : Int), (bool data 128 c).2) := by
    simp only [number, sign, size, Bool.false_eq_true, ite_false, one]
  have r : Runs m data (s, c) (m.answer s (number data (m.signed s) (m.bits s) c).1, (number data (m.signed s) (m.bits s) c).2) := .next on .here
  rw [e] at r
  exact ⟨_, r, all _⟩

/-- Reading n of them, if I holds for all that have been read -/
theorem each (I : Array β → State → Prop) (f : Nat → StateM Coder β) (n : Nat)
    (one : ∀ xs : Array β, xs.size < n → Follows m data (I xs) (f xs.size) (fun v => I (xs.push v))) :
    Follows m data (I #[]) ((Array.range n).mapM f) (fun xs s => xs.size = n ∧ I xs s) := by
  induction n with
  | zero =>
    rw [show Array.range 0 = #[] from rfl, Array.mapM_empty]
    exact result (fun s h => ⟨rfl, h⟩)
  | succ n ih =>
    have more : Array.range (n + 1) = (Array.range n).push n := by simp [Array.range_succ]
    rw [more, Places.map_push]
    refine (ih (fun xs h => one xs (by omega))).bind (fun xs => ?_)
    intro s c h
    obtain ⟨size, ok⟩ := h
    subst size
    exact ((one xs (by omega)).bind (fun v => result (after := fun ys s => ys.size = xs.size + 1 ∧ I ys s) (fun s h => ⟨by simp, h⟩))) s c ok

end Follows

/-- The same for a program in C that does one step for each of them -/
theorem steps_each (step : State × Coder → State × Coder) (I : Array β → State → Prop) (f : Nat → StateM Coder β) (n : Nat)
    (one : ∀ (xs : Array β) (s : State) (c : Coder), xs.size < n → I xs s →
      (step (s, c)).2 = (f xs.size c).2 ∧ I (xs.push (f xs.size c).1) (step (s, c)).1) (s : State) (c : Coder) (start : I #[] s) :
    let y := (List.range n).foldl (fun x _ => step x) (s, c)
    y.2 = ((Array.range n).mapM f c).2 ∧ ((Array.range n).mapM f c).1.size = n ∧ I ((Array.range n).mapM f c).1 y.1 := by
  induction n with
  | zero =>
    rw [show Array.range 0 = #[] from rfl, Array.mapM_empty]
    exact ⟨rfl, rfl, start⟩
  | succ n ih =>
    have more : Array.range (n + 1) = (Array.range n).push n := by simp [Array.range_succ]
    obtain ⟨h1, h2, h3⟩ := ih (fun xs s c h => one xs s c (by omega))
    rw [more, Places.map_push, List.range_succ, List.foldl_append]
    generalize (List.range n).foldl (fun x _ => step x) (s, c) = y at h1 h3 ⊢
    obtain ⟨t, d⟩ := y
    simp only at h1 h3
    obtain ⟨g1, g2⟩ := one _ t d (by omega) h3
    rw [h2] at g1 g2
    have after : (do let vs ← (Array.range n).mapM f; let v ← f n; return vs.push v : StateM Coder (Array β)) c =
        (((Array.range n).mapM f c).1.push (f n ((Array.range n).mapM f c).2).1, (f n ((Array.range n).mapM f c).2).2) := rfl
    rw [after, ← h1]
    exact ⟨g1, by simp [h2], g2⟩

end Kotsubu.Spec.Vp8.HeaderSame
