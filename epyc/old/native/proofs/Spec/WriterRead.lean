import Spec.WriterCanonical
import Spec.WriterPack

/-! # Reading one word or one canonical code

With each bit both interval decoders double the number read so far.
A later row starts far enough ahead that no earlier row can accept the
prefix. For the tree decoder it suffices to follow one branch at a time. -/

namespace Kotsubu.Spec.Writer

private theorem read_low {f file i n x} (h : f ≠ .jpeg) (fit : x < 2 ^ n)
    (feed : Feeds f file i (low n x)) : lowBits file i n = .ok x := by
  induction n generalizing i x with
  | zero =>
    have : x = 0 := by simpa using fit
    subst x
    rfl
  | succ n ih =>
    rw [low_succ] at feed
    obtain ⟨head, tail⟩ := feed.cons
    rw [bit, ite_eq_right h] at head
    rw [Nat.pow_succ] at fit
    rw [lowBits, head, read_bind, ih (by omega) tail, read_bind, read_pure, testBit_zero_value,
      Nat.add_comm, Nat.div_add_mod]

private theorem read_high {file i n x} (fit : x < 2 ^ n)
    (feed : Feeds .jpeg file i (high n x)) : highBits file i n = .ok x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using fit
    subst x
    rfl
  | succ n ih =>
    rw [high_succ] at feed
    obtain ⟨start, last⟩ := feed.append
    rw [high_length] at last
    have b : highBit file (i + n) = .ok (x.testBit 0).toNat := last.cons.1
    rw [Nat.pow_succ] at fit
    rw [highBits, ih (by omega) start, read_bind, b, read_bind, read_pure, testBit_zero_value,
      Nat.div_add_mod]

theorem read_word {f file i} {w : Word} (fit : w.value < 2 ^ w.size)
    (feed : Feeds f file i (w.bits f)) :
    (if f = .jpeg then highBits file i w.size else lowBits file i w.size) = .ok w.value := by
  obtain ⟨n, x⟩ := w
  split
  · subst f; exact read_high fit feed
  · rename_i h
    rw [bits_low h] at feed
    exact read_low h fit feed

private theorem one_bit {file i b bs} (feed : Feeds .webp file i (b :: bs)) :
    Vp8l.readBits 1 file i = .ok (b.toNat, i + 1) := by
  have head : lowBit file i = .ok b.toNat := feed.cons.1
  simp only [Vp8l.readBits, lowBits, head, read_bind, read_pure, Nat.mul_zero, Nat.add_zero]

private theorem tree_step (left right : Vp8l.Code) (b : Bool) {file i}
    (head : Vp8l.readBits 1 file i = .ok (b.toNat, i + 1)) :
    (Vp8l.Code.next left right).read file i = (if b then right else left).read file (i + 1) := by
  change (Vp8l.readBits 1 file i >>= fun (x, j) =>
    (if x = 0 then left.read else right.read) file j) = _
  rw [head, read_bind]
  cases b <;> rfl

theorem tree_read {file i s bs} {tree : Vp8l.Code} (mem : (s, bs) ∈ paths tree)
    (feed : Feeds .webp file i bs) : tree.read file i = .ok (s, i + bs.length) := by
  induction tree generalizing i bs with
  | symbol a =>
    simp [paths] at mem
    obtain ⟨rfl, rfl⟩ := mem
    rfl
  | next left right ihl ihr =>
    rw [paths, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨⟨a, p⟩, child, e⟩ := List.mem_map.mp h
      cases e
      rw [tree_step _ _ false (one_bit feed), List.length_cons,
        show i + (p.length + 1) = i + 1 + p.length by omega]
      exact ihl child feed.cons.2
    · obtain ⟨⟨a, p⟩, child, e⟩ := List.mem_map.mp h
      cases e
      rw [tree_step _ _ true (one_bit feed), List.length_cons,
        show i + (p.length + 1) = i + 1 + p.length by omega]
      exact ihr child feed.cons.2

private theorem suffix_bound (p : List Bool) (v : Nat) :
    p.foldl extend v < (v + 1) * 2 ^ p.length := by
  induction p generalizing v with
  | nil => simp
  | cons b p ih =>
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ', ← Nat.mul_assoc]
    have bound : extend v b + 1 ≤ (v + 1) * 2 := by
      have := b.toNat_le
      unfold extend
      omega
    exact Nat.lt_of_lt_of_le (ih _) (Nat.mul_le_mul_right _ bound)

private theorem later {n first d x s : Nat} {rs} (mem : (d, x, s) ∈ series n first rs) :
    n ≤ d ∧ first * 2 ^ (d - n) ≤ x := by
  induction rs generalizing n first with
  | nil => simp [series] at mem
  | cons row rest ih =>
    rw [series, List.mem_append] at mem
    rcases mem with h | h
    · obtain ⟨j, _, e⟩ := List.mem_mapIdx.mp h
      cases e
      simp
    · obtain ⟨le, bound⟩ := ih h
      refine ⟨by omega, ?_⟩
      rw [show d - n = d - (n + 1) + 1 by omega, Nat.pow_succ', ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) bound

private theorem miss {n first count d x s v : Nat} {rs p}
    (mem : (d, x, s) ∈ series (n + 1) (2 * (first + count)) rs)
    (length : n + (p : List Bool).length = d)
    (value : p.foldl extend v = x) : first + count ≤ v := by
  have ⟨le, bound⟩ := later mem
  have lt := suffix_bound p v
  rw [value, show p.length = d - (n + 1) + 1 by omega, Nat.pow_succ', ← Nat.mul_assoc] at lt
  have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound lt)
  omega

private theorem jpeg_at (pre row tail : List Nat) (j : Nat) (hj : j < row.length) :
    (pre ++ (row ++ tail)).toArray[pre.length + j]! = row[j] := by
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_toArray,
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem_append_left hj]

/-- Start reading at any intermediate row with the value of the prefix.
    The rest of the bits supply the remaining digits of the entry. -/
private theorem read_rows (file : File) {n first d x s i v : Nat} {rs : List (List Nat)}
    {p : List Bool} (mem : (d, x, s) ∈ series n first rs)
    (length : n + p.length = d + 1) (value : p.foldl extend v = x) :
    (Feeds .deflate file i p →
      Deflate.symbol file (intervals first rs) i v = .ok (s, i + p.length)) ∧
    (∀ pre : List Nat, Feeds .jpeg file i p →
      Jpeg.decode (pre ++ rs.flatten).toArray file i v first pre.length (rs.map List.length) =
        .ok (s, i + p.length)) := by
  induction rs generalizing n first i v p with
  | nil => simp [series] at mem
  | cons row rest ih =>
    have depth := (later mem).1
    cases p with
    | nil => simp only [List.length_nil] at length; omega
    | cons b p =>
      simp only [List.length_cons] at length ⊢
      rw [List.foldl_cons] at value
      rw [series, List.mem_append] at mem
      rcases mem with h | h
      · obtain ⟨j, hj, e⟩ := List.mem_mapIdx.mp h
        cases e
        have empty : p = [] := List.length_eq_zero_iff.mp (by omega)
        subst p
        have found : 2*v + b.toNat = first + j := value
        constructor
        · intro feed
          have head : lowBit file i = .ok b.toNat := feed.cons.1
          simp only [intervals, Deflate.symbol, head, read_bind, found,
            ite_eq_left (Nat.le_add_right first j), Nat.add_sub_cancel_left,
            List.getElem?_toArray, List.getElem?_eq_getElem hj]
          rfl
        · intro pre feed
          have head : highBit file i = .ok b.toNat := feed.cons.1
          simp only [List.map_cons, List.flatten_cons, Jpeg.decode, head, read_bind, found,
            ite_eq_left (Nat.add_lt_add_left hj first), Nat.add_sub_cancel_left, jpeg_at _ _ _ _ hj]
          rfl
      · have next := miss h (by omega) value
        have step := ih (i := i + 1) h (by omega) value
        rw [show i + (p.length + 1) = i + 1 + p.length by omega]
        change first + row.length ≤ 2*v + b.toNat at next
        constructor
        · intro feed
          have head : lowBit file i = .ok b.toNat := feed.cons.1
          have ge : first ≤ 2*v + b.toNat := by omega
          have out : row.length ≤ 2*v + b.toNat - first := by omega
          simp only [intervals, Deflate.symbol, head, read_bind, ite_eq_left ge,
            List.getElem?_toArray, List.getElem?_eq_none out]
          exact step.1 feed.cons.2
        · intro pre feed
          have head : highBit file i = .ok b.toNat := feed.cons.1
          have tail := step.2 (pre ++ row) feed.cons.2
          rw [List.append_assoc, List.length_append] at tail
          simp only [List.map_cons, List.flatten_cons, Jpeg.decode, head, read_bind,
            ite_eq_right (Nat.not_lt.mpr next)]
          exact tail

theorem read_entry {file : File} {n x s i : Nat} {rs : List (List Nat)}
    (mem : (n, x, s) ∈ series 1 0 rs) (fit : x < 2 ^ n) :
    (Feeds .deflate file i (high n x) →
      Deflate.symbol file (intervals 0 rs) i = .ok (s, i + (high n x).length)) ∧
    (Feeds .jpeg file i (high n x) →
      (jpegTable rs).decode file i = .ok (s, i + (high n x).length)) := by
  have h := read_rows file (i := i) mem (by simp [Nat.add_comm]) (high_value fit)
  exact ⟨h.1, h.2 []⟩

end Kotsubu.Spec.Writer
