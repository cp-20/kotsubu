import Spec.JpegLengths
import Spec.JpegJoined

/-! # Reading the two arrays produced by make_code

Expand the byte counts in row order and pair them with the symbol
bytes from the reversed list. The number of leaves includes one
dummy. Removing its place leaves exactly as many lengths as symbols,
so neither array is cut short when constructing the table. -/

namespace Kotsubu.Spec.Jpeg.HeaderRows
open Histogram TreeBound Writer

def expand (r : Rows) : Nat → List Nat
  | 0 => []
  | n + 1 => expand r n ++ List.replicate (r n) n

theorem below {r : Rows} {n k : Nat} (member : k ∈ expand r n) : k < n := by
  induction n with
  | zero => simp [expand] at member
  | succ n ih =>
    rw [expand, List.mem_append, List.mem_replicate] at member
    exact member.elim (fun h => Nat.lt_succ_of_lt (ih h)) (fun h => h.2 ▸ Nat.lt_succ_self n)

theorem ordered (r : Rows) (n : Nat) : (expand r n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => simp [expand]
  | succ n ih =>
    rw [expand]
    refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
    · generalize r n = count
      induction count with
      | zero => simp
      | succ i ok =>
        rw [List.replicate_succ]
        exact List.pairwise_cons.mpr ⟨fun k h => Nat.le_of_eq (List.mem_replicate.mp h).2.symm, ok⟩
    · intro i hi j hj
      rw [(List.mem_replicate.mp hj).2]
      exact Nat.le_of_lt (below hi)

theorem counted (r : Rows) {n k : Nat} (small : k < n) : (expand r n).count k = r k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [expand, List.count_append]
    by_cases eq : k = n
    · subst k
      have zero : (expand r n).count n = 0 := by
        apply Classical.byContradiction
        intro h
        have bad := (present (ds := expand r n) (r := fun i => (expand r n).count i)
          (fun _ => rfl) n).mpr h
        exact (Nat.lt_irrefl n) (below bad)
      rw [zero]
      simp
    · rw [ih (by omega)]
      rw [show (List.replicate (r n) n).count k = 0 from ?_, Nat.add_zero]
      apply Classical.byContradiction
      intro other
      have member := (present (ds := List.replicate (r n) n)
        (r := fun i => (List.replicate (r n) n).count i) (fun _ => rfl) k).mpr other
      exact eq (List.mem_replicate.mp member).2

def widths (r : Rows) (d : Nat) := expand (Lengths.copied r d) 17

def header (words : List Nat) (r : Rows) (d : Nat) : Table :=
  (Insertion.symbols words).zip (widths r d)

theorem bytes {r : Rows} {d : Nat} (last : Lengths.Last r d) :
    Lengths.Bytes r d (widths r d) := by
  have allRows {n : Nat} {f : Rows} (endAt : n = 17) (eq : f = Lengths.copied r d) :
      Lengths.Bytes r d (expand f n) := by
    rw [endAt, eq]
    exact ⟨last, fun _ h => Nat.le_of_lt_succ (below h), fun _ h => counted _ (Nat.lt_succ_of_le h)⟩
  unfold widths
  apply allRows
  · decide
  · rfl

theorem number {weights : List Nat} {a b}
    (sorted : weights.Pairwise (· ≤ ·)) (nz : ∀ w ∈ weights, 0 < w)
    (run : Queues.Joined (Queues.fromList weights) ⟨[], [.join a b]⟩) :
    (depths (.join a b)).length = weights.length + 1 := by
  obtain ⟨good, _, start⟩ := Queues.initial sorted nz
  have count := (Queues.preserved good run).2.2.trans start
  simpa only [Queues.sum, Queues.all, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Queues.size] using count

theorem arrays {words : List Nat} {a b r t d}
    (sorted : (Insertion.weights words).Pairwise (· ≤ ·))
    (nz : ∀ w ∈ Insertion.weights words, 0 < w)
    (low : (Insertion.weights words).sum < 2 ^ 32)
    (few : (Insertion.weights words).length ≤ 256)
    (run : Queues.Joined (Queues.fromList (Insertion.weights words)) ⟨[], [.join a b]⟩)
    (rows : records r (depths (.join a b))) (walk : Walk 63 r t) (last : Lengths.Last t d) :
    (header words t d).map Prod.fst = Insertion.symbols words ∧
    (header words t d).map Prod.snd = widths t d := by
  have tree := Queues.complete sorted nz low few run
  have count := (Lengths.complete tree rows walk (bytes last)).2.1.trans (number sorted nz run)
  have equal : (widths t d).length = (Insertion.symbols words).length := by
    simpa only [Insertion.symbols, Insertion.weights, List.length_reverse, List.length_map]
      using Nat.add_right_cancel count
  simp [header, List.map_fst_zip, List.map_snd_zip, equal]
/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.below' depends on axioms: [propext] -/
#guard_msgs in #print axioms below

/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered

/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted

/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms number

/-- info: 'Kotsubu.Spec.Jpeg.HeaderRows.arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms arrays

end Kotsubu.Spec.Jpeg.HeaderRows
