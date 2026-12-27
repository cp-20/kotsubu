import Spec.WriterRuns
import Spec.Vp8l

/-! # A reader gets the lengths of codes from the bits of their runs

WriterRuns.lean says what the runs of add_lengths() mean. Here, they are in a file: at each place there is a codeword for the
number of a run, and its additional bits follow. Then `readLengths`, the definition of the format, gives the same lengths, and
0 for the symbols behind them. It ends behind the last run. That write_lengths() writes these bits isn't proven here. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code readLengths readBits)

/-- How many additional bits a number of the head has -/
def moreBits (s : Nat) : Nat := if s = 16 then 2 else if s = 17 then 3 else if s = 18 then 7 else 0

/-- This run is at place i of the file, and the next one at place `next`. -/
def RunAt (code : Code) (f : File) (s x i next : Nat) : Prop :=
  ∃ mid, code.read f i = .ok (s, mid) ∧ lowBits f mid (moreBits s) = .ok x ∧ next = mid + moreBits s

theorem expand_length (s x last : Nat) : 1 ≤ (expand s x last).length := by
  simp only [expand]; split
  · simp only [List.length_replicate]; omega
  · split
    · simp only [List.length_replicate]; omega
    · split
      · simp only [List.length_replicate]; omega
      · simp

/-- A rule that is kept reads nothing. -/
theorem kept (f : File) (i : Nat) : (liftM (Except.ok () : Read Unit) : Vp8l.Bits Unit) f i = .ok ((), i) := rfl

/-- One run -/
theorem read_run {code : Code} {f : File} {s x i next n left last : Nat} (there : RunAt code f s x i next) (fits : Fits s x)
    (room : (expand s x last).length ≤ left) {rest : List Nat} {stop : Nat}
    (then' : readLengths code n (left - (expand s x last).length) (lastOf s last) f next = .ok (rest, stop)) :
    readLengths code (n + 1) left last f i = .ok (expand s x last ++ rest, stop) := by
  obtain ⟨mid, symbol, more, rfl⟩ := there
  have some := expand_length s x last
  obtain ⟨left, rfl⟩ : ∃ k, left = k + 1 := ⟨left - 1, by omega⟩
  have small := fits.1
  by_cases a : s = 16
  · subst a
    simp only [moreBits, expand, lastOf, if_true, List.length_replicate, show (16 = 0 ∨ 16 ≤ 16) = True by decide] at more room then' ⊢
    simp [readLengths, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, symbol, more, room, kept, then']
  by_cases b : s = 17
  · subst b
    simp only [moreBits, expand, lastOf, if_true, if_false, a, List.length_replicate, show (17 = 0 ∨ 16 ≤ 17) = True by decide] at more room then' ⊢
    simp [readLengths, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, symbol, more, room, kept, then']
  by_cases c : s = 18
  · subst c
    simp only [moreBits, expand, lastOf, if_true, if_false, a, b, List.length_replicate, show (18 = 0 ∨ 16 ≤ 18) = True by decide] at more room then' ⊢
    simp [readLengths, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, symbol, more, room, kept, then']
  · have low : ¬ 16 ≤ s := by omega
    simp only [moreBits, expand, lastOf, a, b, c, low, if_false, or_false, List.length_singleton, Nat.add_zero, Nat.add_sub_cancel] at more room then' ⊢
    simp [readLengths, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, symbol, a, b, c, kept, then']

theorem expanded_grows (s x : Nat → Nat) (j d : Nat) : (expanded s x j).1.length + d ≤ (expanded s x (j + d)).1.length := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := expand_length (s (j + d)) (x (j + d)) (expanded s x (j + d)).2
    show _ ≤ ((expanded s x (j + d)).1 ++ expand (s (j + d)) (x (j + d)) (expanded s x (j + d)).2).length
    rw [List.length_append]; omega

/-- **All runs.** The first m of them mean `all`, and the alphabet has `size` symbols. -/
theorem read_runs {code : Code} {f : File} {s x at' : Nat → Nat} {m size : Nat} (there : ∀ j < m, RunAt code f (s j) (x j) (at' j) (at' (j + 1)))
    (fits : ∀ j < m, Fits (s j) (x j)) (room : (expanded s x m).1.length ≤ size) :
    readLengths code m size 8 f (at' 0) = .ok ((expanded s x m).1 ++ .replicate (size - (expanded s x m).1.length) 0, at' m) := by
  -- From any run on
  have all : ∀ k j, j + k = m → ∃ rest, readLengths code k (size - (expanded s x j).1.length) (expanded s x j).2 f (at' j) = .ok (rest, at' m) ∧
      (expanded s x j).1 ++ rest = (expanded s x m).1 ++ .replicate (size - (expanded s x m).1.length) 0 := by
    intro k
    induction k with
    | zero =>
      intro j e
      obtain rfl : j = m := by omega
      exact ⟨_, by simp only [readLengths]; rfl, rfl⟩
    | succ k ih =>
      intro j e
      obtain ⟨rest, reads, same⟩ := ih (j + 1) (by omega)
      have grows := expanded_grows s x (j + 1) k
      rw [show j + 1 + k = m by omega] at grows
      simp only [expanded, List.length_append] at reads same grows
      refine ⟨expand (s j) (x j) (expanded s x j).2 ++ rest, ?_, by rw [← List.append_assoc]; exact same⟩
      exact read_run (there j (by omega)) (fits j (by omega)) (by omega) (by rw [Nat.sub_sub]; exact reads)
  obtain ⟨rest, reads, same⟩ := all m 0 (by omega)
  simp only [expanded, List.length_nil, Nat.sub_zero, List.nil_append] at reads same
  rw [reads, same]

end Kotsubu.Spec.Writer.Followed
