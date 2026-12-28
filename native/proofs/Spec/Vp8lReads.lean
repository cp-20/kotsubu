import Spec.Vp8lSteps

/-! # What the proofs of the reader say about a lossless picture

The proofs of vp8l-picture.c run the program of Vp8lSteps.lean next to the reader, and compare its pixels with any picture
(SMALL_FOLLOWED in native/vp8l-picture.h, and PICTURE_FOLLOWED for a large one). In the end, either something is wrong with
the picture, or all pixels of the reader are those of the picture. `Told` is what they say. If the file is valid, the pixels are those of the definition then. -/

namespace Kotsubu.Spec.Vp8l.Steps

open StepsFollowed Same

/-- All pixels are there, and nothing is wrong. The reader stops then. -/
def Complete (s : State) : Prop := s.steps.wrong = 0 ∧ s.steps.done = s.steps.all ∧ s.steps.part = 0

/-- What is proven about a reader that begins in the state `s`, gives the numbers `out` for the colors, and ends at the bit `last`.
    It says this for any picture, although it only knows the file. -/
def Told (any : Any) (c : Coding) (behind : Nat → Nat) (f : File) (s : State) (out : Nat → Nat) (last : Nat) : Prop :=
  ∀ picture : Nat → Nat, ∃ k t, run any c behind picture f k s = .ok t ∧
    (∀ m, m < k → ∀ u, run any c behind picture f m s = .ok u → ¬ Complete u) ∧
    (t.steps.wrong ≠ 0 ∨ (Complete t ∧ t.steps.«at» = last ∧ ∀ n, n < s.steps.all → out n = picture n))

/-- Nothing good comes after this state: something is wrong, or there is no room for another pixel. -/
def Over (s : State) : Prop := s.steps.wrong ≠ 0 ∨ s.steps.done = s.steps.all

theorem push_over (any : Any) {s : State} (h : Over s) (v there : Nat) : (stepsPush any s v there).steps.wrong ≠ 0 := by
  unfold stepsPush
  rcases h with h | h
  · by_cases a : ((v != there) || decide (s.steps.done ≥ s.steps.all)) = true <;> simp only [a] <;> repeat' split <;> simp_all
  · have a : ((v != there) || decide (s.steps.done ≥ s.steps.all)) = true := by simp [h]
    simp only [a]
    repeat' split <;> simp_all

theorem copy_over (any : Any) {s : State} (h : Over s) (v there : Nat) : (stepsCopy any s v there).steps.wrong ≠ 0 := by
  have := push_over any h v there
  unfold stepsCopy
  simp only
  split <;> exact this

/-- After one more step, something is wrong, or the program is within a pixel that has no room. -/
theorem symbol_over (any : Any) {s : State} (h : Over s) (symbol size behind there near : Nat) :
    let t := stepsSymbol any s symbol size behind there near
    t.steps.wrong ≠ 0 ∨ (t.steps.done = t.steps.all ∧ t.steps.part ≠ 0) := by
  intro t
  have moved : Over { s with steps.«at» := (s.steps.«at» + size) % 2 ^ 32 } := h
  show (stepsSymbol any s symbol size behind there near).steps.wrong ≠ 0 ∨ _
  simp only [t]
  unfold stepsSymbol
  simp only
  split
  · unfold stepsGreen
    simp only
    split
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h, by simp⟩
    · split
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨h, by simp⟩
      · exact .inl (push_over any moved _ _)
  · split
    · rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h, by simp⟩
    · split
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨h, by simp⟩
      · split
        · exact .inl (push_over any (s := { s with steps.«at» := (s.steps.«at» + size) % 2 ^ 32 }) moved _ _)
        · unfold stepsDistance
          simp only
          rcases h with h | h <;> repeat' split
          all_goals first
            | exact .inl h
            | (left; simp; done)
            | (right; refine ⟨h, ?_⟩; simp; done)

theorem step_over {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File} {s t : State} (h : Over s)
    (e : step any c behind picture f s = .ok t) : t.steps.wrong ≠ 0 ∨ (t.steps.done = t.steps.all ∧ t.steps.part ≠ 0) := by
  unfold step at e
  split at e
  · cases e
    exact .inl (copy_over any h _ _)
  · cases r : (codeFor (c.group s.steps.x s.steps.y) s.steps.part).read f s.steps.«at» with
    | error e' => rw [r] at e; cases e
    | ok p =>
      rw [r] at e
      cases e
      exact symbol_over any h _ _ _ _ _

theorem run_over {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File} (n : Nat) {s t : State} (h : Over s)
    (e : run any c behind picture f (n + 1) s = .ok t) : t.steps.wrong ≠ 0 ∨ (t.steps.done = t.steps.all ∧ t.steps.part ≠ 0) := by
  induction n generalizing s with
  | zero =>
    rw [run] at e
    cases r : step any c behind picture f s with
    | error e' => rw [r] at e; cases e
    | ok u =>
      rw [r] at e
      cases e
      exact step_over h r
  | succ n ih =>
    rw [run] at e
    cases r : step any c behind picture f s with
    | error e' => rw [r] at e; cases e
    | ok u =>
      rw [r] at e
      refine ih ?_ e
      rcases step_over h r with a | a
      · exact .inl a
      · exact .inr a.1

/-- No step changes how many pixels there are to be. -/
theorem push_all (any : Any) (s : State) (v there : Nat) : (stepsPush any s v there).steps.all = s.steps.all := by
  unfold stepsPush
  simp only
  repeat' split
  all_goals rfl

theorem step_all {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File} {s t : State}
    (e : step any c behind picture f s = .ok t) : t.steps.all = s.steps.all := by
  unfold step at e
  split at e
  · cases e
    unfold stepsCopy
    simp only
    split <;> exact push_all any s _ _
  · cases r : (codeFor (c.group s.steps.x s.steps.y) s.steps.part).read f s.steps.«at» with
    | error e' => rw [r] at e; cases e
    | ok p =>
      rw [r] at e
      cases e
      unfold stepsSymbol stepsGreen stepsDistance
      simp only
      repeat' split
      all_goals first | rfl | (simp only [push_all])

/-- **The reader gives the pixels of the definition**, and ends at the same bit, if the file has a picture. -/
theorem told_picture {c : Coding} (small : Small c) (any : Any) (behind : Nat → Nat) (f : File) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (h : readPixels c f i = .ok (g, j)) (hj : j < 2 ^ 32) (s : State) (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = 0)
    {out : Nat → Nat} {last : Nat} (told : Told any c behind f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) out last) :
    last = j ∧ ∀ n, n < c.w * c.h → out n = argb g.values[n]! := by
  obtain ⟨t, ⟨n, hn⟩, wrong, done, part, ends⟩ := reads_picture small any behind f right h hj s empty
  obtain ⟨k, u, hu, first, says⟩ := told fun n => argb g.values[n]!
  have all : ∀ (n : Nat) (a b : State), run any c behind (fun n => argb g.values[n]!) f n a = .ok b → b.steps.all = a.steps.all := by
    intro n
    induction n with
    | zero => intro a b e; cases e; rfl
    | succ n ih =>
      intro a b e
      rw [run] at e
      cases r : step any c behind (fun n => argb g.values[n]!) f a with
      | error e' => rw [r] at e; cases e
      | ok m =>
        rw [r] at e
        rw [ih m b e]
        exact step_all r
  have complete : Complete t := ⟨wrong, by rw [all n _ t hn, done]; rfl, part⟩
  have most : k ≤ n := by
    refine Nat.le_of_not_lt fun less => first n less t hn complete
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le most
  rw [run_add any c behind _ f k m _ u hu] at hn
  cases m with
  | zero =>
    cases hn
    rcases says with bad | ⟨_, a, b⟩
    · exact absurd wrong bad
    · exact ⟨by rw [← a, ends], b⟩
  | succ m =>
    have over : Over u := by
      rcases says with bad | ⟨a, _⟩
      · exact .inl bad
      · exact .inr a.2.1
    rcases run_over m over hn with bad | bad
    · exact absurd wrong bad
    · exact absurd part bad.2

end Kotsubu.Spec.Vp8l.Steps
