import Spec.Vp8l

/-! # The codewords in the proofs about C code

The proofs about `native/vp8l-codes.c` calculate where each codeword begins, instead of making a tree
of all codes. This file has the same calculation as `vp8l-codes.h`, with the same names, and proves
that it says the same as the trees of `Spec/Vp8l.lean`, for all lengths. `native/test/codes.c` compares the
C text with RFC 1951. -/

namespace Kotsubu.Spec.Vp8l

/- All sequences of 15 bits are numbers below 2^15, whose highest bit comes first in the file. A codeword
   with n bits begins 2^(15 - n) of them. -/

/-- any_ends[n]: how many symbols have a codeword with n bits at most -/
def ends (lengths : List Nat) (n : Nat) : Nat := (lengths.filter fun length => 1 ≤ length ∧ length ≤ n).length

/-- any_first[n]: the first codeword with n bits. It comes right behind those with n - 1 bits. -/
def first (lengths : List Nat) : (n : Nat) → Nat
  | 0 | 1 => 0
  | n + 1 => first lengths n + (ends lengths n - ends lengths (n - 1)) * 2 ^ (15 - n)

/-- PLACE(k, n): codeword k, if it has n bits. The symbols are in the order of their lengths, then of their numbers. -/
def place (lengths : List Nat) (k n : Nat) : Nat := first lengths n + (k - ends lengths (n - 1)) * 2 ^ (15 - n)

/-- CODES_COMPLETE: nothing is left behind the last codeword. -/
def isComplete (lengths : List Nat) : Bool := place lengths (ends lengths 15) 15 = 2 ^ 15

/-- Where each codeword begins, its length and its symbol -/
def words (lengths : List Nat) : List (Nat × Nat × Nat) :=
  (leaves lengths).mapIdx fun k (n, s) => (place lengths k n, n, s)

/-- The same for a tree: a bit says whether the lower or the upper half of the places follows. -/
def Code.words : Code → (start depth : Nat) → List (Nat × Nat × Nat)
  | symbol s, start, depth => [(start, depth, s)]
  | next zero one, start, depth => zero.words start (depth + 1) ++ one.words (start + 2 ^ (14 - depth)) (depth + 1)

/-- All lists of so many lengths up to `most` -/
def allLengths (most : Nat) : (symbols : Nat) → List (List Nat)
  | 0 => [[]]
  | symbols + 1 => (allLengths most symbols).flatMap fun rest => (List.range (most + 1)).map (· :: rest)

/-- This is what the calculation says, too. A single symbol has no bits, and no table of codewords. -/
def isRight (lengths : List Nat) : Read Code → Bool
  | .ok (.symbol s) => (leaves lengths).map (·.2) = [s]
  | .ok code => isComplete lengths && code.words 0 0 = words lengths
  | .error _ => !isComplete lengths

/-- The tree and the calculation say the same. -/
def agree (lengths : List Nat) : Bool := isRight lengths (codeOf lengths)

-- Examples for the theorem always_agree
#guard (allLengths 4 4).all agree
#guard isRight [0, 1, 0, 0, 0, 0] (.ok (.symbol 1)) && !isRight [0, 1, 0, 0, 0, 0] (.ok (.symbol 0))
#guard isComplete ((List.range 15).map (· + 1) ++ [15]) && !isComplete (.replicate 255 8)

/-! ## They agree for all lengths -/

/-- The places of codewords with these lengths, if one comes right behind the other -/
def inRow : (start : Nat) → List (Nat × Nat) → List (Nat × Nat × Nat)
  | _, [] => []
  | start, (n, s) :: rest => (start, n, s) :: inRow (start + 2 ^ (15 - n)) rest

/-- How many places they take -/
def taken : List (Nat × Nat) → Nat
  | [] => 0
  | (n, _) :: rest => 2 ^ (15 - n) + taken rest

theorem taken_append (l m : List (Nat × Nat)) : taken (l ++ m) = taken l + taken m := by
  induction l with
  | nil => simp [taken]
  | cons x l ih => simp [taken, ih, Nat.add_assoc]

theorem inRow_append (l m : List (Nat × Nat)) (start : Nat) :
    inRow start (l ++ m) = inRow start l ++ inRow (start + taken l) m := by
  induction l generalizing start with
  | nil => simp [inRow, taken]
  | cons x l ih => simp [inRow, taken, ih, Nat.add_assoc]

/-- A tree has its leaves in a row, and they fill its places. -/
theorem tree_inRow (levels depth : Nat) (l : List (Nat × Nat)) (c : Code) (rest : List (Nat × Nat))
    (h : levels + depth = 15) (ht : tree levels depth l = some (c, rest)) :
    ∃ p, l = p ++ rest ∧ taken p = 2 ^ levels ∧ ∀ start, c.words start depth = inRow start p := by
  induction levels generalizing depth l c rest with
  | zero =>
    cases l with
    | nil => simp [tree] at ht
    | cons x l =>
      obtain ⟨n, s⟩ := x
      by_cases hn : n = depth
      · simp [tree, hn] at ht
        obtain ⟨rfl, rfl⟩ := ht
        refine ⟨[(n, s)], rfl, ?_, ?_⟩
        · simp [taken, show 15 - n = 0 by omega]
        · simp [Code.words, inRow, hn]
      · simp [tree, hn] at ht
  | succ levels ih =>
    cases l with
    | nil => simp [tree] at ht
    | cons x l =>
      obtain ⟨n, s⟩ := x
      by_cases hn : n = depth
      · simp [tree, hn] at ht
        obtain ⟨rfl, rfl⟩ := ht
        refine ⟨[(n, s)], rfl, ?_, ?_⟩
        · simp [taken, show 15 - n = levels + 1 by omega]
        · simp [Code.words, inRow, hn]
      · simp only [tree, hn, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq, Prod.exists] at ht
        obtain ⟨zero, r, hz, one, r', ho, rfl, rfl⟩ := ht
        obtain ⟨p, hp, tp, wp⟩ := ih (depth + 1) _ _ _ (by omega) hz
        obtain ⟨q, hq, tq, wq⟩ := ih (depth + 1) _ _ _ (by omega) ho
        refine ⟨p ++ q, by rw [hp, hq, List.append_assoc], by rw [taken_append, tp, tq, Nat.pow_succ]; omega, ?_⟩
        intro start
        rw [Code.words, wp, wq, inRow_append, tp, show 14 - depth = levels by omega]

/-- There is a tree if there are enough leaves, in the order of their lengths. -/
theorem tree_there (levels depth : Nat) (l : List (Nat × Nat)) (h : levels + depth = 15)
    (sorted : l.Pairwise (·.1 ≤ ·.1)) (inside : ∀ x ∈ l, depth ≤ x.1 ∧ x.1 ≤ 15) (enough : 2 ^ levels ≤ taken l) :
    ∃ c rest, tree levels depth l = some (c, rest) := by
  induction levels generalizing depth l with
  | zero =>
    cases l with
    | nil => simp [taken] at enough
    | cons x l =>
      have := inside x (by simp)
      exact ⟨.symbol x.2, l, by simp [tree, show x.1 = depth by omega]⟩
  | succ levels ih =>
    cases l with
    | nil => have := Nat.two_pow_pos (levels + 1); simp [taken] at enough
    | cons x l =>
      by_cases hn : x.1 = depth
      · exact ⟨.symbol x.2, l, by simp [tree, hn]⟩
      · have deeper : ∀ y ∈ x :: l, depth + 1 ≤ y.1 ∧ y.1 ≤ 15 := by
          intro y hy
          have hx := inside x (by simp)
          have := inside y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := (List.pairwise_cons.mp sorted).1 y hy
            omega
        rw [Nat.pow_succ] at enough
        obtain ⟨zero, r, hz⟩ := ih (depth + 1) (x :: l) (by omega) sorted deeper (by omega)
        obtain ⟨p, hp, tp, -⟩ := tree_inRow levels (depth + 1) _ _ _ (by omega) hz
        rw [hp] at sorted deeper enough
        rw [taken_append, tp] at enough
        obtain ⟨one, r', ho⟩ := ih (depth + 1) r (by omega) (List.pairwise_append.mp sorted).2.1
          (fun y hy => deeper y (List.mem_append_right p hy)) (by omega)
        exact ⟨.next zero one, r', by simp [tree, hn, hz, ho]⟩

/-- The symbols with n + 1 bits -/
def withBits (lengths : List Nat) (n : Nat) : List (Nat × Nat) := lengths.zipIdx.filter fun (length, _) => length = n + 1

theorem withBits_length (lengths : List Nat) (n : Nat) :
    (withBits lengths n).length = (lengths.filter fun length => length = n + 1).length := by
  unfold withBits
  generalize 0 = from_
  induction lengths generalizing from_ with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = n + 1 <;> simp [List.zipIdx_cons, h, ih]

theorem withBits_bits (lengths : List Nat) (n : Nat) : ∀ x ∈ withBits lengths n, x.1 = n + 1 := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

theorem ends_succ (lengths : List Nat) (n : Nat) : ends lengths (n + 1) = ends lengths n + (withBits lengths n).length := by
  rw [withBits_length]
  unfold ends
  induction lengths with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> split <;> simp_all <;> omega

/-- The leaves with up to n bits -/
def shorter (lengths : List Nat) (n : Nat) : List (Nat × Nat) := (List.range n).flatMap (withBits lengths)

theorem shorter_succ (lengths : List Nat) (n : Nat) : shorter lengths (n + 1) = shorter lengths n ++ withBits lengths n := by
  simp [shorter, List.range_succ]

theorem ends_eq (lengths : List Nat) (n : Nat) : ends lengths n = (shorter lengths n).length := by
  induction n with
  | zero =>
    simp only [ends, shorter, List.range_zero, List.flatMap_nil, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro a _
    simp
    omega
  | succ n ih => rw [ends_succ, shorter_succ, List.length_append, ih]

theorem taken_same (l : List (Nat × Nat)) (n : Nat) (h : ∀ x ∈ l, x.1 = n) : taken l = l.length * 2 ^ (15 - n) := by
  induction l with
  | nil => simp [taken]
  | cons x l ih =>
    rw [taken, ih fun y hy => h y (List.mem_cons_of_mem x hy), h x (by simp), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem inRow_same (l : List (Nat × Nat)) (n start : Nat) (h : ∀ x ∈ l, x.1 = n) :
    inRow start l = l.mapIdx fun k x => (start + k * 2 ^ (15 - n), x.1, x.2) := by
  induction l generalizing start with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    rw [inRow, ih _ fun y hy => h y (List.mem_cons_of_mem x hy), List.mapIdx_cons, hx]
    simp [Nat.succ_mul, Nat.add_assoc, Nat.add_comm]

theorem first_eq (lengths : List Nat) (n : Nat) : first lengths (n + 1) = taken (shorter lengths n) := by
  induction n with
  | zero => simp [first, shorter, taken]
  | succ n ih =>
    rw [first, ih, shorter_succ, taken_append, taken_same _ _ (withBits_bits lengths n), Nat.add_sub_cancel, ends_succ,
      Nat.add_sub_cancel_left]
    intro h
    omega

theorem places_eq (lengths : List Nat) (n : Nat) :
    ((shorter lengths n).mapIdx fun k (x : Nat × Nat) => (place lengths k x.1, x.1, x.2)) = inRow 0 (shorter lengths n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shorter_succ, List.mapIdx_append, ih, inRow_append, inRow_same _ (n + 1) _ (withBits_bits lengths n)]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      have := withBits_bits lengths n _ (List.getElem_mem (by simpa using h1))
      simp only [List.getElem_mapIdx, this, place, first_eq, Nat.add_sub_cancel, ends_eq, Nat.zero_add]

theorem leaves_eq (lengths : List Nat) : leaves lengths = shorter lengths 15 := rfl

theorem words_eq (lengths : List Nat) : words lengths = inRow 0 (leaves lengths) := places_eq lengths 15

theorem isComplete_iff (lengths : List Nat) : isComplete lengths = true ↔ taken (leaves lengths) = 2 ^ 15 := by
  have : place lengths (ends lengths 15) 15 = taken (leaves lengths) := by
    rw [leaves_eq, shorter_succ, taken_append, taken_same _ _ (withBits_bits lengths 14), place, first_eq, ends_succ lengths 14,
      show 15 - 1 = 14 from rfl, Nat.add_sub_cancel_left]
  simp [isComplete, this]

theorem leaves_inside (lengths : List Nat) : ∀ x ∈ leaves lengths, 1 ≤ x.1 ∧ x.1 ≤ 15 := by
  intro x hx
  obtain ⟨n, hn, hx⟩ := List.mem_flatMap.mp hx
  have := withBits_bits lengths n x hx
  have := List.mem_range.mp hn
  omega

theorem leaves_sorted (lengths : List Nat) : (leaves lengths).Pairwise (·.1 ≤ ·.1) := by
  rw [leaves_eq, shorter, List.pairwise_flatMap]
  constructor
  · intro n _
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    rw [withBits_bits lengths n x hx, withBits_bits lengths n y hy]
    exact Nat.le_refl _
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro n m h x hx y hy
    rw [withBits_bits lengths n x hx, withBits_bits lengths m y hy]
    omega

/-- For all lengths, the tree exists if and only if the calculation says that the code is complete, and then
    each symbol has the codeword that the calculation gives. If only one symbol has a length, the tree is this symbol. -/
theorem always_agree (lengths : List Nat) : agree lengths = true := by
  unfold agree isRight codeOf
  split
  · rename_i s h
    split at h
    · rename_i hl; cases h; simp [hl]
    · split at h
      · rename_i code ht
        obtain ⟨p, hp, -, wp⟩ := tree_inRow 15 0 _ _ _ rfl ht
        cases h
        have := wp 0
        rw [List.append_nil] at hp
        rw [← hp] at this
        cases hl : leaves lengths with
        | nil => rw [hl] at this; simp [Code.words, inRow] at this
        | cons x l =>
          rw [hl] at this
          have hx := leaves_inside lengths x (by simp [hl])
          simp [Code.words, inRow] at this
          omega
      · cases h
  · rename_i code hs h
    split at h
    · cases h; exact absurd rfl (hs _)
    · split at h
      · rename_i code ht
        obtain ⟨p, hp, tp, wp⟩ := tree_inRow 15 0 _ _ _ rfl ht
        cases h
        rw [List.append_nil] at hp
        rw [← hp] at tp wp
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(isComplete_iff lengths).mpr tp, by simp [words_eq, wp]⟩
      · cases h
  · rename_i h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn
        have : ¬ isComplete lengths = true := by
          rw [isComplete_iff]
          intro full
          obtain ⟨c, rest, ht⟩ := tree_there 15 0 _ rfl (leaves_sorted lengths)
            (fun x hx => ⟨Nat.zero_le _, (leaves_inside lengths x hx).2⟩) (Nat.le_of_eq full.symm)
          obtain ⟨p, hp, tp, -⟩ := tree_inRow 15 0 _ _ _ rfl ht
          cases rest with
          | nil => exact hn _ ht
          | cons x rest =>
            rw [hp, taken_append, tp, taken] at full
            have := Nat.two_pow_pos (15 - x.1)
            omega
        simpa using this

/-! ## Counting -/

/-- COUNTED: the proofs about C code assume that there are numbers which count the entries with the length n in front
    of each place of a list. Here they are. They are never larger than the place. -/
theorem counted_exists (list : List Nat) (n : Nat) : ∃ counted : Nat → Nat, counted 0 = 0 ∧ (∀ j, counted j ≤ j) ∧
    ∀ j (h : j < list.length), counted (j + 1) = counted j + if list[j] % 16 = n then 1 else 0 := by
  refine ⟨fun j => (list.take j).countP (· % 16 = n), by simp, fun j => ?_, fun j h => ?_⟩
  · exact Nat.le_trans List.countP_le_length (by simp; omega)
  · show List.countP _ (list.take (j + 1)) = _
    rw [List.take_succ_eq_append_getElem h, List.countP_append, List.countP_singleton]
    simp only [decide_eq_true_eq]

end Kotsubu.Spec.Vp8l
