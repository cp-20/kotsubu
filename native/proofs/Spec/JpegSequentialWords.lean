import Spec.JpegCheckedAC
import Spec.JpegTrailing

/-! # Adjacent sequential JPEG intervals

Use the same vector of end offsets for every observed coefficient.
The end of one interval is the start of the next, even when they are
separated by whole runs of sixteen zero coefficients. -/

namespace Kotsubu.Spec.Jpeg.SequentialWords
open Sparse BandProgram

def slice (t : List Nat) (lo hi : Nat) := (t.take hi).drop lo

theorem attach {lo hi : Nat} (t : List Nat) (ordered : lo ≤ hi) :
    t.take lo ++ slice t lo hi = t.take hi := by
  have h := List.take_append_drop lo (t.take hi)
  rw [List.take_take, Nat.min_eq_left ordered] at h
  exact h

def regions (t : List Nat) (e : Nat → Nat) (side : Nat) : Nat → Levels → Prop
  | _, [] => True
  | k, (i, v) :: xs =>
    (e (k - 1) < e i ∧ ∃ a b, CheckedAC.Interval 7 side (i - k) a b v
      (slice t (e (k - 1)) (e i))) ∧ regions t e side (i + 1) xs

variable {t : List Nat} {e : Nat → Nat} {side k : Nat} {xs : Levels}

theorem through (h : regions t e side k xs) :
    t.take (e (endAt k xs - 1)) =
      t.take (e (k - 1)) ++ (inputs 3 side (code k xs)).map (TokenBuffer.value 3) := by
  induction xs generalizing k with
  | nil => simp [code, endAt, inputs]
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    obtain ⟨⟨lt, a, b, record⟩, more⟩ := h
    have tail := ih more
    rw [Nat.add_sub_cancel] at tail
    rw [endAt, tail, code]
    have piece := CheckedAC.exactWords (mode := 3) record (.inr rfl) rfl
    unfold inputs at piece ⊢
    rw [List.flatMap_append, List.map_append, piece, ← List.append_assoc, attach t (Nat.le_of_lt lt)]

def lastWord (side : Nat) := side * 256 * 128

theorem stop (side : Nat) :
    (inputs 3 side [Trailing.marker 3 1]).map (TokenBuffer.value 3) = [lastWord side] := by
  simp [inputs, Trailing.marker, BandStep.stream, EndCodes.stop, Fragments.put, Fragments.head,
    Fragments.first, Kinds.token, TokenBuffer.value, Passes.shift, lastWord]

structure Final (t : List Nat) (e : Nat → Nat) (side next : Nat) : Prop where
  start : e 0 = 0
  size : e (next - 1) + (if next ≤ 63 then 1 else 0) = t.length
  marker : next ≤ 63 → t[e (next - 1)]? = some (lastWord side)

theorem finish (last : Final t e side (endAt 1 xs)) (seen : regions t e side 1 xs) :
    t = (Trailing.tokens 3 side 1 63 1 xs).map (TokenBuffer.value 3) := by
  have front := through seen
  rw [show 1 - 1 = 0 by rfl, last.start, List.take_zero, List.nil_append] at front
  have len := last.size
  unfold Trailing.tokens Trailing.program
  by_cases need : endAt 1 xs ≤ 63
  · rw [ite_eq_left need] at len ⊢
    obtain ⟨lt, value⟩ := List.getElem?_eq_some_iff.mp (last.marker need)
    have all := List.take_succ_eq_append_getElem lt
    rw [len, List.take_length, front, value] at all
    rw [all]
    have ending := stop side
    unfold inputs at ending ⊢
    rw [List.flatMap_append, List.map_append, ending]
  · rw [ite_eq_right need] at len ⊢
    rw [Nat.add_zero] at len
    rw [len, List.take_length] at front
    rw [List.append_nil]
    exact front
/-- info: 'Kotsubu.Spec.Jpeg.SequentialWords.attach' depends on axioms: [propext] -/
#guard_msgs in #print axioms attach

/-- info: 'Kotsubu.Spec.Jpeg.SequentialWords.through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms through

/-- info: 'Kotsubu.Spec.Jpeg.SequentialWords.stop' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms stop

/-- info: 'Kotsubu.Spec.Jpeg.SequentialWords.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish

end Kotsubu.Spec.Jpeg.SequentialWords
