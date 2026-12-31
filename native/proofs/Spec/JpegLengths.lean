import Spec.JpegHistogram
import Spec.JpegInsertion

/-! # The length bytes in the JPEG Huffman header

The search through rows 16 to 1 finds a positive last counter.
After taking out one word there is a second word at the same
depth. Casting the remaining counts to bytes preserves them.
This relates the recorded C loops to the validity check used
by the code-numbering and token readers. -/

namespace Kotsubu.Spec.Jpeg.Lengths
open Histogram TreeBound Writer

structure Last (r : Rows) (d : Nat) : Prop where
  limit : d ≤ 16
  stopped : d = 0 ∨ r d ≠ 0
  skipped : ∀ k, d < k → k ≤ 16 → r k = 0

/-- Subtract one in the 32-bit row and copy the low byte. -/
def copied (r : Rows) (d k : Nat) := ((r k + 2 ^ 32 - mark k d) % 2 ^ 32) % 256

structure Bytes (r : Rows) (d : Nat) (lengths : List Nat) : Prop where
  last : Last r d
  fits : ∀ k ∈ lengths, k ≤ 16
  row : ∀ k, k ≤ 16 → lengths.count k = copied r d k

theorem deepest {ds r d} (tree : Balance.Tree ds) (table : records r ds)
    (short : ∀ k ∈ ds, k ≤ 16) (search : Last r d) :
    Balance.deepest ds d := by
  have top (k) (h : k ∈ ds) : k ≤ d := by
    apply Nat.le_of_not_lt
    exact fun lt => (present table k).mp h (search.skipped k lt (short k h))
  refine ⟨?_, top⟩
  rcases search.stopped with zero | stop
  · cases ds with
    | nil => have := tree.full; simp [Balance.space63] at this
    | cons a as' =>
      have := (tree.range a List.mem_cons_self).1
      have := top a List.mem_cons_self
      omega
  · exact (present table d).mpr stop

theorem exact_count {r : Rows} {ds d rest} (table : records r ds) (p : ds.Perm (d :: rest))
    (tree : Reserve.complete rest d) (few : rest.length ≤ 256) (k : Nat) :
    copied r d k = rest.count k := by
  have byte := Reserve.byte tree few k
  have count : r k = rest.count k + mark k d := by
    rw [table, p.count_eq k, List.count_cons]
    by_cases eq : k = d
    · subst d
      simp [mark]
    · simp [mark, Ne.symm eq]
  have sub : r k + 2 ^ 32 - mark k d = rest.count k + 2 ^ 32 := by omega
  unfold copied
  rw [sub, Nat.add_mod_right, Nat.mod_eq_of_lt (show rest.count k < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt byte]

theorem removed {ds r d lengths} (tree : Balance.Tree ds) (table : records r ds)
    (short : ∀ k ∈ ds, k ≤ 16) (out : Bytes r d lengths) :
    ds.Perm (d :: lengths) ∧ Reserve.complete lengths d := by
  obtain ⟨here, top⟩ := deepest tree table short out.last
  obtain ⟨left, right, eq⟩ := List.append_of_mem here
  have p : ds.Perm (d :: (left ++ right)) := by rw [eq]; exact List.perm_middle
  have moved := Balance.moved tree p
  have bound (k) (h : k ∈ left ++ right) : k ≤ d :=
    top k (p.mem_iff.mpr (List.mem_cons_of_mem _ h))
  have final := (Balance.shortened moved (.same _) bound out.last.limit).1
  have few : (left ++ right).length ≤ 256 := by
    have limit := moved.few
    rw [List.length_cons] at limit
    omega
  have same : lengths.Perm (left ++ right) := by
    apply List.perm_iff_count.mpr
    intro k
    by_cases ok : k ≤ 16
    · exact (out.row k ok).trans (exact_count table p final few k)
    · have absent (xs : List Nat) (small : ∀ j ∈ xs, j ≤ 16) : xs.count k = 0 := by
        apply Classical.byContradiction
        intro ne
        have h := (present (ds := xs) (r := fun i => xs.count i) (fun _ => rfl) k).mpr ne
        exact ok (small k h)
      rw [absent lengths out.fits, absent (left ++ right)
        (fun j h => Nat.le_trans (bound j h) out.last.limit)]
  have perm := p.trans (List.Perm.cons d same.symm)
  exact ⟨perm, (Balance.shortened (Balance.moved tree perm) (.same _)
    (fun k h => bound k (same.mem_iff.mp h)) out.last.limit).1⟩

theorem complete {ds r t d lengths} (tree : Balance.Tree ds) (table : records r ds)
    (run : Walk 63 r t) (out : Bytes t d lengths) :
    Reserve.complete lengths d ∧ lengths.length + 1 = ds.length ∧ d ∈ lengths := by
  obtain ⟨es, final, size, counts, short⟩ := finished tree table run
  obtain ⟨perm, result⟩ := removed final counts short out
  exact ⟨result, perm.length_eq.symm.trans size, Reserve.another result⟩

/-- Observations from order_symbols, both passes over the
    Huffman tree, shorten_codes and the two header arrays. -/
structure Built (rows : List Nat) (count : Nat → Nat) (table : Table) : Prop where
  passes : ∃ words a b r t d,
    Insertion.Moved (rows.map (Insertion.word count)) words ∧
    Queues.Joined (Queues.fromList (Insertion.weights words)) ⟨[], [.join a b]⟩ ∧
    records r (depths (.join a b)) ∧ Walk 63 r t ∧ Bytes t d (table.map Prod.snd) ∧
    table.map Prod.fst = Insertion.symbols words
  increasing : (table.map Prod.snd).Pairwise (· ≤ ·)

theorem made {rows : List Nat} {count : Nat → Nat} {table : Table}
    (once : rows.Nodup) (byte : ∀ s ∈ rows, s < 256) (positive : ∀ s ∈ rows, 0 < count s)
    (small : (rows.map count).sum < 2 ^ 32) (few : rows.length ≤ 256)
    (built : Built rows count table) :
    valid .jpeg 256 table ∧ HeaderNames.tracked rows (table.map Prod.fst) := by
  obtain ⟨words, a, b, r, t, d, sorted, joined, counts, walk, out, names⟩ := built.passes
  obtain ⟨tree, kept⟩ := Insertion.tree byte positive small few sorted joined
  have reserved := (complete tree counts walk out).1
  rw [← names] at kept
  exact ⟨Reserve.valid_table once byte few kept built.increasing reserved, kept⟩

/-- info: 'Kotsubu.Spec.Jpeg.Lengths.deepest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deepest

/-- info: 'Kotsubu.Spec.Jpeg.Lengths.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exact_count

/-- info: 'Kotsubu.Spec.Jpeg.Lengths.removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms removed

/-- info: 'Kotsubu.Spec.Jpeg.Lengths.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

/-- info: 'Kotsubu.Spec.Jpeg.Lengths.made' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms made

end Kotsubu.Spec.Jpeg.Lengths
