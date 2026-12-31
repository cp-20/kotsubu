import Spec.JpegQueues

/-! # From JPEG symbol frequencies to the initial queues

An insertion keeps the prefix in place and moves just the words
that crossed the new one. Only the last unmoved key is compared
with the incoming key at loop exit. The low bytes of the sorted
words are read backwards, while the high bits are taken forwards
to feed the two queues. -/

namespace Kotsubu.Spec.Jpeg.Insertion
open TreeBound

/-- The cut left by insert_symbol, with the sentinel excluded. -/
structure Cut (left right : List Nat) (key : Nat) : Prop where
  stopped : left = [] ∨ ∃ xs last, left = xs ++ [last] ∧ last ≤ key
  shifted : ∀ x ∈ right, key < x

inductive Moved : List Nat → List Nat → Prop where
  | first (key : Nat) : Moved [key] [key]
  | insert {input left right key} : Moved input (left ++ right) → Cut left right key →
      Moved (input ++ [key]) (left ++ key :: right)

theorem ordered {input words} (record : Moved input words) :
    words.Pairwise (· ≤ ·) ∧ words.Perm input := by
  induction record with
  | first => exact ⟨by simp, .refl _⟩
  | @insert input left right key _ cut ih =>
    obtain ⟨sorted, perm⟩ := ih
    obtain ⟨before, after, across⟩ := List.pairwise_append.mp sorted
    have low (x : Nat) (hx : x ∈ left) : x ≤ key := by
      rcases cut.stopped with nil | ⟨xs, last, eq, less⟩
      · simp [nil] at hx
      rw [eq] at before hx
      rcases List.mem_append.mp hx with member | here
      · exact Nat.le_trans ((List.pairwise_append.mp before).2.2 x member last (by simp)) less
      · obtain rfl := List.mem_singleton.mp here
        exact less
    constructor
    · refine List.pairwise_append.mpr ⟨before, List.pairwise_cons.mpr ⟨?_, after⟩, ?_⟩
      · intro y member
        exact Nat.le_of_lt (cut.shifted y member)
      · intro x hx y hy
        rcases List.mem_cons.mp hy with rfl | member
        · exact low x hx
        · exact across x hx y member
    · have tail : (input ++ [key]).Perm (key :: input) := by simp
      exact List.perm_middle.trans ((List.Perm.cons key perm).trans tail.symm)

/-- In C the low byte is the symbol. The upper bits are the
    number of occurrences, with room for all 32 count bits. -/
def word (count : Nat → Nat) (s : Nat) := 256 * count s + s

def weights (words : List Nat) := words.map (· / 256)

def symbols (words : List Nat) := (words.map (· % 256)).reverse

theorem fields {count : Nat → Nat} {s} (small : s < 256) (bound : count s < 2 ^ 32) :
    word count s < 2 ^ 40 ∧ word count s / 256 = count s ∧ word count s % 256 = s := by
  unfold word
  omega

theorem separated {rows words : List Nat} {count : Nat → Nat}
    (byte : ∀ s ∈ rows, s < 256) (bound : ∀ s ∈ rows, count s < 2 ^ 32)
    (record : Moved (rows.map (word count)) words) :
    (weights words).Pairwise (· ≤ ·) ∧ (weights words).Perm (rows.map count) ∧
    (symbols words).Perm rows := by
  obtain ⟨sorted, perm⟩ := ordered record
  have high : weights (rows.map (word count)) = rows.map count := by
    unfold weights
    rw [List.map_map]
    exact List.map_congr_left fun s h => (fields (byte s h) (bound s h)).2.1
  have low : (rows.map (word count)).map (· % 256) = rows := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id rows]
    exact List.map_congr_left fun s h => (fields (byte s h) (bound s h)).2.2
  refine ⟨?_, ?_, ?_⟩
  · unfold weights
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} h => Nat.div_le_div_right h) sorted
  · rw [← high]
    exact perm.map _
  · have p := perm.map (· % 256)
    rw [low] at p
    exact (List.reverse_perm _).trans p

theorem tracked {rows words : List Nat} {count : Nat → Nat}
    (byte : ∀ s ∈ rows, s < 256) (bound : ∀ s ∈ rows, count s < 2 ^ 32)
    (record : Moved (rows.map (word count)) words) :
    HeaderNames.tracked rows (symbols words) := by
  have p := (separated byte bound record).2.2
  refine ⟨p.length_eq, ?_⟩
  intro i s present
  exact List.mem_iff_getElem?.mp (p.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨i, present⟩))

private theorem same_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b xs => simp [Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem ready {rows words : List Nat} {count : Nat → Nat}
    (byte : ∀ s ∈ rows, s < 256) (positive : ∀ s ∈ rows, 0 < count s)
    (small : (rows.map count).sum < 2 ^ 32) (few : rows.length ≤ 256)
    (record : Moved (rows.map (word count)) words) :
    (weights words).Pairwise (· ≤ ·) ∧ (∀ w ∈ weights words, 0 < w) ∧
    (weights words).sum < 2 ^ 32 ∧ (weights words).length ≤ 256 ∧
    HeaderNames.tracked rows (symbols words) := by
  have bound (s) (h : s ∈ rows) : count s < 2 ^ 32 := by
    obtain ⟨left, right, eq⟩ := List.append_of_mem h
    rw [eq] at small
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at small
    omega
  obtain ⟨sorted, p, _⟩ := separated byte bound record
  refine ⟨sorted, ?_, by rwa [same_sum p], ?_, tracked byte bound record⟩
  · intro w member
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (p.mem_iff.mp member)
    exact positive s hs
  · rwa [p.length_eq, List.length_map]

theorem tree {rows words : List Nat} {count : Nat → Nat} {a b}
    (byte : ∀ s ∈ rows, s < 256) (positive : ∀ s ∈ rows, 0 < count s)
    (small : (rows.map count).sum < 2 ^ 32) (few : rows.length ≤ 256)
    (record : Moved (rows.map (word count)) words)
    (built : Queues.Joined (Queues.fromList (weights words)) ⟨[], [.join a b]⟩) :
    Balance.Tree (depths (.join a b)) ∧ HeaderNames.tracked rows (symbols words) := by
  obtain ⟨order, nz, total, limit, kept⟩ := ready byte positive small few record
  exact ⟨Queues.complete order nz total limit built, kept⟩

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms separated

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tracked

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

/-- info: 'Kotsubu.Spec.Jpeg.Insertion.tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tree

end Kotsubu.Spec.Jpeg.Insertion
