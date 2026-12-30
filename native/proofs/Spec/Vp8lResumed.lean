import Spec.Vp8lCache

/-! # Successive calls of the reader of a lossless picture

The next call uses the previous state, including the bit cursor, the cache
and any overlap in a copy. Only the prefix before the call has to be kept.
No claim is made about the unused bytes of a lap. -/

namespace Kotsubu.Spec.Vp8l.Cache

open Kotsubu.Spec.Vp8l.Steps StepsFollowed

/-- A call may read several symbols or finish a copy. On a successful
    return it is between pixels, past all the ones it has just supplied.
    The program stops at a complete picture. -/
structure Piece (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File)
    (n : Nat) (s t : State) (before after : Nat → Nat) : Prop where
  took : run any c behind picture f n s = .ok t
  first : ∀ m, m < n → ∀ u, run any c behind picture f m s = .ok u → ¬ Complete u
  boundary : t.steps.wrong = 0 → t.steps.part = 0
  advances : t.steps.wrong = 0 → s.steps.done ≤ t.steps.done
  kept : t.steps.wrong = 0 → ∀ i, i < s.steps.done → after i = before i
  supplies : t.steps.wrong = 0 → ∀ i, s.steps.done ≤ i → i < t.steps.done → after i = picture i

variable {any : Any} {c : Coding} {behind picture before between after : Nat → Nat}
  {f : File} {m n : Nat} {s t u : State}

theorem Piece.total (r : Piece any c behind picture f n s t before after) :
    t.steps.all = s.steps.all := by
  have h := r.took
  clear r
  induction n generalizing s with
  | zero => cases h; rfl
  | succ n ih =>
    rw [run] at h
    cases e : step any c behind picture f s with
    | error e' => rw [e] at h; cases h
    | ok w =>
      rw [e] at h
      exact (ih h).trans (step_all e)

/-- A later return at a pixel boundary cannot repair an earlier error. -/
theorem Piece.earlier (r : Piece any c behind picture f n s t before after)
    (good : t.steps.wrong = 0) : s.steps.wrong = 0 := by
  have took := r.took
  cases n with
  | zero => cases took; exact good
  | succ n =>
    apply Classical.byContradiction
    intro wrong
    rcases run_over n (.inl wrong) took with failed | incomplete
    · exact failed good
    · exact incomplete.2 (r.boundary good)

/-- Reading across a lap, or leaving the fast loop for the ordinary
    reader, keeps the prefix and concatenates the two intervals of pixels. -/
theorem Piece.join (a : Piece any c behind picture f m s t before between)
    (b : Piece any c behind picture f n t u between after) :
    Piece any c behind picture f (m + n) s u before after := by
  refine ⟨?_, ?_, b.boundary, ?_, ?_, ?_⟩
  · rw [run_add any c behind picture f m n s t a.took]
    exact b.took
  · intro i short v reached
    by_cases early : i < m
    · exact a.first i early v reached
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    rw [run_add any c behind picture f m k s t a.took] at reached
    exact b.first k (by omega) v reached
  · intro good
    exact Nat.le_trans (a.advances (b.earlier good)) (b.advances good)
  · intro good i old
    have mid := b.earlier good
    rw [b.kept good i (Nat.lt_of_lt_of_le old (a.advances mid)), a.kept mid i old]
  · intro good i lo hi
    by_cases old : i < t.steps.done
    · rw [b.kept good i old]
      exact a.supplies (b.earlier good) i lo old
    · exact b.supplies good i (Nat.le_of_not_lt old) hi

/-- The observations of a reader that used a loop with a color cache.
    Each run of the program is for a possible picture. -/
def Resumed (any : Any) (c : Coding) (behind : Nat → Nat) (f : File) (s : State)
    (out : Nat → Nat) (last : Nat) : Prop :=
  ∀ picture, ∃ n t, Piece any c behind picture f n s t (fun _ => 0) out ∧
    (t.steps.wrong ≠ 0 ∨ Complete t ∧ t.steps.«at» = last)

theorem Resumed.told {out : Nat → Nat} {last : Nat} (r : Resumed any c behind f s out last)
    (start : s.steps.done = 0) : Told any c behind f s out last := by
  intro p
  obtain ⟨k, v, part, finished⟩ := r p
  refine ⟨k, v, part.took, part.first, ?_⟩
  rcases finished with wrong | ⟨complete, atEnd⟩
  · exact .inl wrong
  refine .inr ⟨complete, atEnd, ?_⟩
  have all := part.total
  intro i hi
  apply part.supplies complete.1 i (by omega)
  rw [complete.2.1, all]
  exact hi

/-- Both the position in the file and the delivered colors agree with
    readPixels, including when a copy has crossed a row boundary. -/
theorem resumed_picture (small : Small c) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (read : readPixels c f i = .ok (g, j)) (bound : j < 2 ^ 32)
    {cache : Slots} (initial : Starts c.cacheBits cache)
    (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = simple cache k)
    {out : Nat → Nat} {last : Nat}
    (r : Resumed any c behind f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) out last) :
    last = j ∧ ∀ k, k < c.w * c.h → out k = argb g.values[k]! := by
  refine told_picture small any behind f right read bound s ?_ (r.told rfl)
  intro k hk
  rw [empty k hk, initial.empty k hk]

end Kotsubu.Spec.Vp8l.Cache
