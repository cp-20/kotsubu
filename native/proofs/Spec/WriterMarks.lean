import Spec.Strict
import Spec.WriterHeadRead

/-! # A code with a single symbol gives it the length 1

RFC 9649 asks for this in 3.7.2.1, and our definition of a strict file, too. Most codes have two lengths or more, so there is nothing
to say about them. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code readBits readCode readNormalCode readLengths codeOf marksSingle readNormalLengths kCodeLengthCodeOrder strictCode)

theorem marks_one {l : List Nat} (h : ∀ x ∈ l, x = 0 ∨ x = 1) : marksSingle l = true := by
  unfold marksSingle
  split
  · next x e =>
    have mem : x ∈ l.filter (· ≠ 0) := by rw [e]; exact List.mem_singleton.mpr rfl
    have := List.mem_filter.mp mem
    rcases h x this.1 with z | z
    · simp [z] at this
    · simp [z]
  · rfl

theorem marks_two {b : Nat → Nat} {size i j : Nat} (order : i < j) (inside : j < size) (hi : b i ≠ 0) (hj : b j ≠ 0) : marksSingle ((List.range size).map b) = true := by
  unfold marksSingle
  split
  · next x e =>
    exfalso
    rw [List.filter_map] at e
    have one := congrArg List.length e
    simp only [List.length_map, List.length_singleton] at one
    obtain ⟨y, only⟩ := List.length_eq_one_iff.mp one
    have a : i ∈ (List.range size).filter ((fun x => decide (x ≠ 0)) ∘ b) := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hi⟩
    have c : j ∈ (List.range size).filter ((fun x => decide (x ≠ 0)) ∘ b) := List.mem_filter.mpr ⟨List.mem_range.mpr inside, by simpa using hj⟩
    rw [only, List.mem_singleton] at a c
    omega
  · rfl

/-- The lengths from which the head of a normal code is made, as in `head_read`. With `flag` = 0, the head doesn't say how many numbers follow. -/
theorem head_lengths {f : File} {b : Nat → Nat} {i k m wide size stop flag : Nat} {code : Code} {all : List Nat} (few : 4 ≤ k ∧ k ≤ 19)
    (count : lowBits f (i + 1) 4 = .ok (k - 4)) (each : ∀ j < k, lowBits f (i + 5 + 3 * j) 3 = .ok (b lengthOrder[j]!))
    (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) (flag' : lowBits f (i + 5 + 3 * k) 1 = .ok flag)
    (kind : (flag = 1 ∧ 2 ≤ m ∧ lowBits f (i + 5 + 3 * k + 1) 3 = .ok wide ∧ lowBits f (i + 5 + 3 * k + 1 + 3) (2 + 2 * wide) = .ok (m - 2) ∧
        readLengths code m size 8 f (i + 5 + 3 * k + 1 + 3 + (2 + 2 * wide)) = .ok (all, stop)) ∨
      (flag = 0 ∧ readLengths code size size 8 f (i + 5 + 3 * k + 1) = .ok (all, stop))) (tree : codeOf ((List.range 19).map b) = .ok code) :
    readNormalLengths size f (i + 1) = .ok (((List.range 19).map b, all), stop) := by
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
  simp only [readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure] at list
  rcases kind with ⟨rfl, two, size', more, lengths⟩ | ⟨rfl, lengths⟩
  · have two' : 2 + (m - 2) = m := by omega
    simp only [readNormalLengths, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, count, four, list, flag', size', more, two',
      all_lengths zeros, tree, lengths, lifted, if_false, show ((1 : Nat) = 0) = False by simp]
  · simp only [readNormalLengths, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, count, four, list, flag',
      all_lengths zeros, tree, lengths, lifted, if_true]

/-- The whole head of a normal code that doesn't say how many numbers follow: as many as symbols in the alphabet -/
theorem head_read_all {f : File} {b : Nat → Nat} {i k size stop : Nat} {code result : Code} {all : List Nat} (few : 4 ≤ k ∧ k ≤ 19)
    (kind : lowBits f i 1 = .ok 0) (count : lowBits f (i + 1) 4 = .ok (k - 4)) (each : ∀ j < k, lowBits f (i + 5 + 3 * j) 3 = .ok (b lengthOrder[j]!))
    (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) (flag : lowBits f (i + 5 + 3 * k) 1 = .ok 0) (tree : codeOf ((List.range 19).map b) = .ok code)
    (lengths : readLengths code size size 8 f (i + 5 + 3 * k + 1) = .ok (all, stop)) (final : codeOf all = .ok result) : readCode size f i = .ok (result, stop) := by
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
  simp only [readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure] at list
  simp only [readCode, readNormalCode, readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, kind, count, four, list, flag,
    Nat.le_refl, decide_true, all_lengths zeros, tree, lengths, final, lifted, kept, if_true, if_false, show ((0 : Nat) = 1) = False by simp]

/-- The reader gets this code, and the rule about single symbols holds. Both end at bit `next`. -/
structure Reads (f : File) (size i : Nat) (code : Code) (next : Nat) : Prop where
  reads : readCode size f i = .ok (code, next)
  strict : strictCode f size i = .ok next

theorem one_bit {f : File} {i x : Nat} (h : lowBits f i 1 = .ok x) : lowBit f i = .ok x := by
  simp only [lowBits, bind, Except.bind, pure, Except.pure] at h
  split at h
  · exact absurd h (by simp)
  · next y e => rw [e]; simpa using h

/-- A normal code -/
theorem normal_strict {f : File} {size i next stop : Nat} {code : Code} {a b : List Nat} (reads : readCode size f i = .ok (code, next)) (kind : lowBits f i 1 = .ok 0)
    (lengths : readNormalLengths size f (i + 1) = .ok ((a, b), stop)) (ma : marksSingle a = true) (mb : marksSingle b = true) : Reads f size i code next := by
  refine ⟨reads, ?_⟩
  simp only [strictCode, one_bit kind, lengths, reads, ma, mb, rule, bind, Except.bind, pure, Except.pure, Bool.and_self, if_true]

/-- The simple form has no lengths. -/
theorem simple_strict {f : File} {size i next : Nat} {code : Code} (reads : readCode size f i = .ok (code, next)) (kind : lowBits f i 1 = .ok 1) : Reads f size i code next := by
  refine ⟨reads, ?_⟩
  simp only [strictCode, one_bit kind, reads, bind, Except.bind, pure, Except.pure, if_false, show ((1 : Nat) = 0) = False by simp]

theorem head_reads {f : File} {b : Nat → Nat} {i k m wide size stop : Nat} {code result : Code} {all : List Nat} (few : 4 ≤ k ∧ k ≤ 19) (runs : 2 ≤ m ∧ m ≤ size)
    (kind : lowBits f i 1 = .ok 0) (count : lowBits f (i + 1) 4 = .ok (k - 4)) (each : ∀ j < k, lowBits f (i + 5 + 3 * j) 3 = .ok (b lengthOrder[j]!))
    (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) (flag : lowBits f (i + 5 + 3 * k) 1 = .ok 1) (size' : lowBits f (i + 5 + 3 * k + 1) 3 = .ok wide)
    (more : lowBits f (i + 5 + 3 * k + 1 + 3) (2 + 2 * wide) = .ok (m - 2)) (tree : codeOf ((List.range 19).map b) = .ok code)
    (lengths : readLengths code m size 8 f (i + 5 + 3 * k + 1 + 3 + (2 + 2 * wide)) = .ok (all, stop)) (final : codeOf all = .ok result)
    (ma : marksSingle ((List.range 19).map b) = true) (mb : marksSingle all = true) : Reads f size i result stop :=
  normal_strict (head_read few runs kind count each zeros flag size' more tree lengths final) kind (head_lengths few count each zeros flag (Or.inl ⟨rfl, runs.1, size', more, lengths⟩) tree) ma mb

theorem head_reads_all {f : File} {b : Nat → Nat} {i k size stop : Nat} {code result : Code} {all : List Nat} (few : 4 ≤ k ∧ k ≤ 19)
    (kind : lowBits f i 1 = .ok 0) (count : lowBits f (i + 1) 4 = .ok (k - 4)) (each : ∀ j < k, lowBits f (i + 5 + 3 * j) 3 = .ok (b lengthOrder[j]!))
    (zeros : ∀ j, k ≤ j → j < 19 → b lengthOrder[j]! = 0) (flag : lowBits f (i + 5 + 3 * k) 1 = .ok 0) (tree : codeOf ((List.range 19).map b) = .ok code)
    (lengths : readLengths code size size 8 f (i + 5 + 3 * k + 1) = .ok (all, stop)) (final : codeOf all = .ok result)
    (ma : marksSingle ((List.range 19).map b) = true) (mb : marksSingle all = true) : Reads f size i result stop :=
  normal_strict (head_read_all few kind count each zeros flag tree lengths final) kind (head_lengths (m := 0) (wide := 0) few count each zeros flag (Or.inr ⟨rfl, lengths⟩) tree) ma mb

end Kotsubu.Spec.Writer.Followed
