import Spec.WriterHead

/-! # A reader gets the lengths of codes from the head of a code

This is the side of the reader: if all parts of the head of a normal code are in a file (RFC 9649, 3.7.2.1.2), one behind the
other, then `readCode`, the definition of the format, gives the code with these lengths. WriterLengthLoops.lean and
WriterWritten.lean are about the C code that writes these parts. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code readLengths readBits readCode readNormalCode codeOf kCodeLengthCodeOrder)

/-- What is no error reads nothing. -/
theorem lifted {α : Type} (x : α) (f : File) (i : Nat) : (liftM (Except.ok x : Read α) : Vp8l.Bits α) f i = .ok (x, i) := rfl

/-- Three bits for each of these numbers -/
theorem three_read (f : File) (b : Nat → Nat) (list : List Nat) : ∀ i, (∀ j (h : j < list.length), lowBits f (i + 3 * j) 3 = .ok (b list[j])) →
    (list.mapM fun s => (do return (s, ← readBits 3) : Vp8l.Bits (Nat × Nat))) f i = .ok (list.map fun s => (s, b s), i + 3 * list.length) := by
  induction list with
  | nil => intro i _; rfl
  | cons s list ih =>
    intro i there
    have first : lowBits f i 3 = .ok (b s) := there 0 (by simp)
    have rest := ih (i + 3) fun j h => by
      have := there (j + 1) (by simp only [List.length_cons]; omega)
      rw [show i + 3 + 3 * j = i + 3 * (j + 1) by omega]; exact this
    rw [List.mapM_cons]
    simp only [readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, first] at rest ⊢
    rw [rest]
    simp only [List.map_cons, List.length_cons]
    congr 2; omega

theorem lookup_given (b : Nat → Nat) (list : List Nat) (s : Nat) : ((list.map fun s => (s, b s)).lookup s).getD 0 = if s ∈ list then b s else 0 := by
  induction list with
  | nil => rfl
  | cons t list ih =>
    simp only [List.map_cons, List.lookup_cons]
    by_cases e : s = t
    · subst e; simp
    · have ne : (s == t) = false := by simpa using e
      simp only [ne, ih, List.mem_cons, e, false_or]

theorem same_order : ∀ j < 19, kCodeLengthCodeOrder[j]? = some lengthOrder[j]! := by decide
theorem whole_order : ∀ s < 19, ∃ j < 19, lengthOrder[j]! = s := by decide

/-- All 19 lengths, if those that aren't in the file are 0 -/
theorem all_lengths {b : Nat → Nat} {k : Nat} (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) :
    ((List.range 19).map fun s => (((kCodeLengthCodeOrder.take k).map fun s => (s, b s)).lookup s).getD 0) = (List.range 19).map b := by
  apply List.map_congr_left
  intro s hs
  obtain ⟨j, hj, is⟩ := whole_order s (List.mem_range.mp hs)
  rw [lookup_given]
  by_cases inside : j < k
  · have mem : s ∈ kCodeLengthCodeOrder.take k := by
      refine List.mem_of_getElem? (i := j) ?_
      rw [List.getElem?_take_of_lt inside, same_order j hj, is]
    rw [if_pos mem]
  · have none := zeros j (by omega) hj
    rw [is] at none
    rw [none]; split <;> rfl

/-- **The whole head of a normal code.** It begins at bit i. There are k lengths for the code of the runs, and m runs. -/
theorem head_read {f : File} {b : Nat → Nat} {i k m wide size stop : Nat} {code result : Code} {all : List Nat} (few : 4 ≤ k ∧ k ≤ 19) (runs : 2 ≤ m ∧ m ≤ size)
    (kind : lowBits f i 1 = .ok 0) (count : lowBits f (i + 1) 4 = .ok (k - 4)) (each : ∀ j < k, lowBits f (i + 5 + 3 * j) 3 = .ok (b lengthOrder[j]!))
    (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) (flag : lowBits f (i + 5 + 3 * k) 1 = .ok 1) (size' : lowBits f (i + 5 + 3 * k + 1) 3 = .ok wide)
    (more : lowBits f (i + 5 + 3 * k + 1 + 3) (2 + 2 * wide) = .ok (m - 2)) (tree : codeOf ((List.range 19).map b) = .ok code)
    (lengths : readLengths code m size 8 f (i + 5 + 3 * k + 1 + 3 + (2 + 2 * wide)) = .ok (all, stop)) (final : codeOf all = .ok result) :
    readCode size f i = .ok (result, stop) := by
  have long : (kCodeLengthCodeOrder.take k).length = k := by rw [List.length_take]; exact Nat.min_eq_left few.2
  have list := three_read f b (kCodeLengthCodeOrder.take k) (i + 1 + 4) fun j h => by
    have lt : j < k := by omega
    have is : (kCodeLengthCodeOrder.take k)[j] = lengthOrder[j]! := by
      have := same_order j (by omega)
      rw [← List.getElem?_take_of_lt lt, List.getElem?_eq_getElem h] at this
      exact Option.some.inj this
    rw [is, show i + 1 + 4 = i + 5 by omega]; exact each j lt
  rw [long, show i + 1 + 4 + 3 * k = i + 5 + 3 * k by omega] at list
  have four : 4 + (k - 4) = k := by omega
  have two : 2 + (m - 2) = m := by omega
  simp only [readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure] at list
  simp only [readCode, readNormalCode, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, kind, count, four, list, flag, size', more, two,
    runs.2, decide_true, eq_self, all_lengths zeros, tree, lengths, final, lifted, kept, if_true, if_false, show ((0 : Nat) = 1) = False by simp, show ((1 : Nat) = 0) = False by simp]

end Kotsubu.Spec.Writer.Followed
