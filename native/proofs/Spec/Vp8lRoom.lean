import Spec.Codewords

/-! # Room for the second tables of lossless WebP

The first eight bits select a leaf or a second table. Each second table
has as many bits as the deepest leaf below that prefix. The code is
canonical, so all leaves of a subtree on the right have at least the
depth of the deepest one on the left. This bounds the sum of all table
sizes, even when one long code forces many short entries to be repeated.
See more_bits and enter_codewords in vp8l-codes.c. -/

namespace Kotsubu.Spec.Vp8l.Room

def longest : Code → Nat
  | .symbol _ => 0
  | .next l r => max (longest l) (longest r) + 1

def shortest : Code → Nat
  | .symbol _ => 0
  | .next l r => min (shortest l) (shortest r) + 1

def count : Code → Nat
  | .symbol _ => 1
  | .next l r => count l + count r

def Canonical : Code → Prop
  | .symbol _ => True
  | .next l r => Canonical l ∧ Canonical r ∧ longest l ≤ shortest r

private def shape (d : Nat) : Code → List (Nat × Nat)
  | .symbol s => [(d, s)]
  | .next l r => shape (d+1) l ++ shape (d+1) r

private theorem shape_count (d : Nat) (c : Code) : (shape d c).length = count c := by
  induction c generalizing d <;> simp_all [shape, count]

private theorem shape_words (d start : Nat) (c : Code) :
    (c.words start d).map Prod.snd = shape d c := by
  induction c generalizing d start <;> simp_all [shape, Code.words]

private theorem shape_row (xs : List (Nat × Nat)) (start : Nat) :
    (inRow start xs).map Prod.snd = xs := by
  induction xs generalizing start <;> simp_all [inRow]

private theorem extremal (d : Nat) (c : Code) :
    (∃ s, (d + longest c, s) ∈ shape d c) ∧ (∃ s, (d + shortest c, s) ∈ shape d c) := by
  induction c generalizing d with
  | symbol s => exact ⟨⟨s, by simp [shape, longest]⟩, ⟨s, by simp [shape, shortest]⟩⟩
  | next l r left right =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := left (d+1)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := right (d+1)
    rw [longest, shortest, shape]
    constructor
    · by_cases h : longest l ≤ longest r
      · refine ⟨u, List.mem_append_right _ ?_⟩
        rw [show d + (max (longest l) (longest r) + 1) = d + 1 + longest r by omega]
        exact hu
      · refine ⟨a, List.mem_append_left _ ?_⟩
        rw [show d + (max (longest l) (longest r) + 1) = d + 1 + longest l by omega]
        exact ha
    · by_cases h : shortest l ≤ shortest r
      · refine ⟨b, List.mem_append_left _ ?_⟩
        rw [show d + (min (shortest l) (shortest r) + 1) = d + 1 + shortest l by omega]
        exact hb
      · refine ⟨v, List.mem_append_right _ ?_⟩
        rw [show d + (min (shortest l) (shortest r) + 1) = d + 1 + shortest r by omega]
        exact hv

private theorem canonical (d : Nat) (c : Code) (h : (shape d c).Pairwise (·.1 ≤ ·.1)) :
    Canonical c := by
  induction c generalizing d with
  | symbol => trivial
  | next l r left right =>
    rw [shape, List.pairwise_append] at h
    obtain ⟨a, ha⟩ := (extremal (d+1) l).1
    obtain ⟨b, hb⟩ := (extremal (d+1) r).2
    have order : d + 1 + longest l ≤ d + 1 + shortest r := h.2.2 _ ha _ hb
    exact ⟨left _ h.1, right _ h.2.1, by omega⟩

theorem shape_of {xs : List Nat} {c : Code} (code : codeOf xs = .ok c) :
    Canonical c ∧ longest c ≤ 15 ∧ count c = ends xs 15 ∧ count c ≤ xs.length := by
  have bound : ends xs 15 ≤ xs.length := List.length_filter_le _ _
  have len : (leaves xs).length = ends xs 15 := (ends_eq xs 15).symm
  unfold codeOf at code
  split at code
  · rename_i s one
    cases code
    rw [one, List.length_singleton] at len
    exact ⟨trivial, by simp [longest], len, by rw [← len] at bound; exact bound⟩
  · split at code
    · rename_i t built
      injection code with eq
      subst c
      obtain ⟨p, hp, _, words⟩ := tree_inRow 15 0 _ _ _ rfl built
      rw [List.append_nil] at hp
      have same : shape 0 t = leaves xs := by rw [← shape_words 0 0, words, shape_row, hp]
      obtain ⟨s, found⟩ := (extremal 0 t).1
      rw [same] at found
      have amount : count t = ends xs 15 := by rw [← shape_count 0, same, len]
      exact ⟨canonical 0 t (same.symm ▸ leaves_sorted xs),
        by simpa using (leaves_inside xs _ found).2, amount, amount ▸ bound⟩
    · cases code

/-- Tables below the first f bits. A leaf exactly at the boundary is
    already present in the first table and uses no entry behind it. -/
def extra : Nat → Code → Nat
  | _, .symbol _ => 0
  | 0, .next l r => 2 ^ longest (.next l r)
  | f + 1, .next l r => extra f l + extra f r

def short : Nat → Code → Nat
  | _, .symbol _ => 1
  | 0, .next _ _ => 0
  | f + 1, .next l r => short f l + short f r

def groups : Nat → Code → Nat
  | _, .symbol _ => 0
  | 0, .next _ _ => 1
  | f + 1, .next l r => groups f l + groups f r

private theorem endpoints (c : Code) : shortest c ≤ longest c ∧ longest c + 1 ≤ count c := by
  induction c with
  | symbol => simp [longest, shortest, count]
  | next l r left right => rw [longest, shortest, count]; omega

/-- A group beginning no earlier than depth d needs two children
    everywhere down to d. Each extra level then costs at least one leaf. -/
theorem needed (c : Code) (d : Nat) (begins : d ≤ shortest c) :
    2 ^ d + longest c ≤ count c + d := by
  induction c generalizing d with
  | symbol s =>
    rw [shortest] at begins
    rw [Nat.eq_zero_of_le_zero begins]
    simp [longest, count]
  | next l r left right =>
    cases d with
    | zero =>
      have := endpoints (.next l r)
      omega
    | succ d =>
      rw [shortest] at begins
      have := left d (by omega)
      have := right d (by omega)
      have := endpoints l
      have := endpoints r
      rw [Nat.pow_succ, longest, count]
      omega

/-- The longest code in the left subtree bounds the shortest in the
    right. The two intermediate powers of two cancel at every fork. -/
theorem charge (c : Code) (f d : Nat) (sorted : Canonical c) (begins : d ≤ shortest c - f) :
    extra f c + short f c + 2 ^ d + (longest c - f) ≤
      count c + 2 ^ (longest c - f) + d := by
  induction c generalizing f d with
  | symbol s =>
    rw [shortest] at begins
    have : d = 0 := by omega
    subst d
    simp [longest, short, extra, count]
  | next l r left right =>
    cases f with
    | zero =>
      have := needed (.next l r) d (by omega)
      rw [extra, short, Nat.sub_zero]
      omega
    | succ f =>
      have := endpoints r
      rw [Canonical] at sorted
      rw [shortest] at begins
      have a := left f d sorted.1 (by omega)
      have b := right f (longest l - f) sorted.2.1 (by omega)
      have same : longest (.next l r) - (f + 1) = longest r - f := by rw [longest]; omega
      rw [same, short, extra, count]
      omega

private theorem bound (f : Nat) (c : Code) :
    extra f c % 2 = 0 ∧ 2 * groups f c ≤ extra f c ∧
      2 * groups f c + 2 ^ (longest c - f) ≤ extra f c + 2 := by
  induction c generalizing f with
  | symbol s => simp [extra, groups, longest]
  | next l r left right =>
    cases f with
    | zero =>
      rw [extra, groups, Nat.sub_zero, longest, Nat.pow_succ]
      have := Nat.two_pow_pos (max (longest l) (longest r))
      omega
    | succ f =>
      have := left f
      have := right f
      rw [longest, extra, groups]
      by_cases h : longest l ≤ longest r
      · rw [Nat.max_eq_right h, Nat.succ_sub_succ_eq_sub]; omega
      · rw [Nat.max_eq_left (by omega), Nat.succ_sub_succ_eq_sub]; omega

private theorem one (f : Nat) (c : Code) (all : longest c ≤ f) : 1 ≤ short f c := by
  induction c generalizing f with
  | symbol => simp [short]
  | next l r left _ =>
    rw [longest] at all
    cases f with
    | zero => omega
    | succ f =>
      rw [short]
      have := left f (by omega)
      omega

/-- If any prefix leads to a second table, each short code can at
    most halve the lower bound on the number of these prefixes. -/
theorem many (f : Nat) (c : Code) (deep : f < longest c) (n : Nat)
    (few : n + short f c ≤ f) : 2 ^ n ≤ groups f c := by
  induction c generalizing f n with
  | symbol => rw [longest] at deep; omega
  | next l r left right =>
    rw [longest] at deep
    cases f with
    | zero => rw [groups, show n = 0 by omega]; exact Nat.le_refl _
    | succ f =>
      rw [short] at few
      rw [groups]
      by_cases a : longest l ≤ f
      · have := one f l a
        have := right f (by omega) n (by omega)
        omega
      by_cases b : longest r ≤ f
      · have := one f r b
        have := left f (by omega) n (by omega)
        omega
      cases n with
      | zero =>
        by_cases h : short f l ≤ f
        · have := left f (by omega) 0 (by omega)
          omega
        · have := right f (by omega) 0 (by omega)
          omega
      | succ n =>
        have := left f (by omega) n (by omega)
        have := right f (by omega) n (by omega)
        rw [Nat.pow_succ]
        omega

def entries (c : Code) := 256 + extra 8 c

/-- The rooms of the three alphabets. The third includes zero or any
    number of cache symbols, in particular each power through 2048. -/
theorem enough {xs : List Nat} {c : Code} (code : codeOf xs = .ok c) :
    (xs.length ≤ 40 → entries c ≤ 410) ∧
    (xs.length ≤ 256 → entries c ≤ 630) ∧
    (∀ cache, xs.length ≤ 280 + cache → entries c ≤ 656 + cache) := by
  obtain ⟨sorted, depth, _, size⟩ := shape_of code
  obtain ⟨even, _, base⟩ := bound 8 c
  have top := charge c 8 0 sorted (Nat.zero_le _)
  unfold entries
  by_cases h : longest c - 8 = 7
  · rw [h] at top base
    refine ⟨?_, ?_, by intro cache green; omega⟩
    · intro distance
      have saves : 5 ≤ short 8 c := by
        apply Nat.le_of_not_lt
        intro small
        have := many 8 c (by omega) 4 (by omega)
        have := many 8 c (by omega) 6 (by omega)
        omega
      omega
    · intro color
      by_cases saves : 2 ≤ short 8 c
      · omega
      have := many 8 c (by omega) 7 (by omega)
      omega
  · have small : 2 ^ (longest c - 8) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨by intro; omega, by intro; omega, by intro cache green; omega⟩

-- Tight examples for distances and colors. There is one unused distance.
private def ending := [11, 12, 13, 14, 15, 15]

#guard ((codeOf ([1, 2, 3, 4, 5] ++ List.replicate 3 9 ++ List.replicate 25 10 ++ ending ++ [0])).toOption.map entries) = some 410
#guard ((codeOf ([1, 2] ++ List.replicate 7 9 ++ List.replicate 241 10 ++ ending)).toOption.map entries) = some 630

/-- info: 'Kotsubu.Spec.Vp8l.Room.shape_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shape_of
/-- info: 'Kotsubu.Spec.Vp8l.Room.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms needed
/-- info: 'Kotsubu.Spec.Vp8l.Room.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms charge
/-- info: 'Kotsubu.Spec.Vp8l.Room.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms many
/-- info: 'Kotsubu.Spec.Vp8l.Room.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enough

end Kotsubu.Spec.Vp8l.Room
