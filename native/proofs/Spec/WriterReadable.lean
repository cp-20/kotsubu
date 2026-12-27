import Spec.WriterNumbered
import Spec.WriterRecover

/-! # A reader finds the symbol of each codeword that we write

WriterMade.lean says that the lengths of make_lengths() are those of a complete code, and WriterNumbered.lean which codeword each
symbol gets. Together, this makes a table that the format allows. So the tree that the definition builds from these lengths
leads from the bits of each codeword to its symbol. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The symbols of a list, with their lengths -/
def tableOf (symbols lengths : Nat → Nat) (n : Nat) : Table := (List.range' 0 n).map fun p => (symbols p, lengths p)

theorem tableOf_succ (s l : Nat → Nat) (n : Nat) : tableOf s l (n + 1) = tableOf s l n ++ [(s n, l n)] := by
  simp only [tableOf, List.range'_concat, List.map_append, List.map_cons, List.map_nil, Nat.zero_add, Nat.one_mul]

theorem count_tally (s l : Nat → Nat) (x n : Nat) : ((tableOf s l n).map Prod.snd).count x = tally l x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tableOf_succ, List.map_append, List.count_append, ih]
    simp only [tally, List.map_cons, List.map_nil, List.count_singleton, beq_iff_eq]

theorem start_first {c : Nat → Nat} {table : Table} {k : Nat} (h : ∀ x, 1 ≤ x → x < k → c x = (table.map Prod.snd).count x) (x : Nat) (small : x ≤ k) :
    start c x = first table x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    cases x with
    | zero => rfl
    | succ x => simp only [start, first]; rw [ih (by omega), h (x + 1) (by omega) (by omega)]

/-- In the order of the list, each symbol gets the next code of its length. -/
theorem assigned (s l : Nat → Nat) (m : Nat) : ∀ (k : Nat) (next : Nat → Nat), assign next ((List.range' k m).map fun p => (s p, l p)) =
    (List.range' k m).map fun p => (l p, next (l p) + (tally l (l p) p - tally l (l p) k), s p) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro k next
    simp only [List.range'_succ, List.map_cons, assign]
    rw [ih]
    congr 1
    · simp only [Nat.sub_self, Nat.add_zero]
    · apply List.map_congr_left
      intro p hp
      have inside := List.mem_range'_1.mp hp
      have up := tally_le l (l p) (show k + 1 ≤ p by omega)
      have more : tally l (l p) (k + 1) = tally l (l p) k + if l k = l p then 1 else 0 := rfl
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show (if l p = l k then next (l p) + 1 else next (l p)) + (tally l (l p) p - tally l (l p) (k + 1)) = next (l p) + (tally l (l p) p - tally l (l p) k)
      by_cases e : l p = l k
      · rw [if_pos e]; rw [if_pos e.symm] at more; omega
      · rw [if_neg e]; rw [if_neg fun h => e h.symm] at more; omega

theorem lookup_range {β : Type} (s : Nat → Nat) (g : Nat → β) (m : Nat) : ∀ k, (∀ p q, k ≤ p → p < q → q < k + m → s p ≠ s q) → ∀ p, k ≤ p → p < k + m →
    ((List.range' k m).map fun p => (s p, g p)).lookup (s p) = some (g p) := by
  induction m with
  | zero => intro k _ p h1 h2; omega
  | succ m ih =>
    intro k other p h1 h2
    simp only [List.range'_succ, List.map_cons, List.lookup_cons]
    by_cases e : p = k
    · subst e; simp only [beq_self_eq_true]
    · have ne : (s p == s k) = false := by
        rw [beq_eq_false_iff_ne]; exact (other k p (Nat.le_refl _) (by omega) h2).symm
      simp only [ne]
      exact ih (k + 1) (fun p q a b c => other p q (by omega) b (by omega)) p (by omega) (by omega)

/-! ## How much of all codewords the lengths take -/

theorem filled_add (c d : Nat → Nat) (most k : Nat) : filled (fun x => c x + d x) most k = filled c most k + filled d most k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [filled]; rw [ih, Nat.add_mul]; omega

theorem filled_one (j most k : Nat) : filled (fun x => if j = x then 1 else 0) most k = if 1 ≤ j ∧ j ≤ k then 2 ^ (most - j) else 0 := by
  induction k with
  | zero => rw [if_neg (by omega)]; rfl
  | succ k ih =>
    simp only [filled]; rw [ih]
    by_cases e : j = k + 1
    · rw [if_neg (by omega), if_pos e, if_pos (by omega), e, Nat.one_mul, Nat.zero_add]
    · by_cases low : 1 ≤ j ∧ j ≤ k
      · rw [if_pos low, if_neg e, if_pos (by omega), Nat.zero_mul, Nat.add_zero]
      · rw [if_neg low, if_neg e, if_neg (by omega), Nat.zero_mul]

theorem space_filled {s l : Nat → Nat} {n most : Nat} (inside : ∀ p < n, 1 ≤ l p ∧ l p ≤ most) : space most (tableOf s l n) = filled (fun x => tally l x n) most most := by
  induction n with
  | zero => exact ((only_longest (c := fun x => tally l x 0) (most := most) (k := most) fun _ _ _ => rfl).2).symm
  | succ n ih =>
    have one := inside n (by omega)
    have both : filled (fun x => tally l x (n + 1)) most most = filled (fun x => tally l x n) most most + 2 ^ (most - l n) := by
      have := filled_add (fun x => tally l x n) (fun x => if l n = x then 1 else 0) most most
      rw [filled_one, if_pos one] at this; exact this
    rw [both, ← ih fun p hp => inside p (by omega), tableOf_succ]
    simp only [space, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem filled_grows (c : Nat → Nat) (most : Nat) {j k : Nat} (h : j ≤ k) : filled c most j ≤ filled c most k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- All shorter codewords are in front of the first one with this length. -/
theorem start_filled (c : Nat → Nat) (most x : Nat) (h : x + 1 ≤ most) : filled c most x = start c (x + 1) * 2 ^ (most - (x + 1)) := by
  induction x with
  | zero => simp only [filled, start, Nat.zero_mul]
  | succ x ih =>
    have half : 2 ^ (most - (x + 1)) = 2 * 2 ^ (most - (x + 1 + 1)) := by
      rw [show most - (x + 1) = most - (x + 1 + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    simp only [filled, start]
    rw [ih (by omega), ← Nat.add_mul, half, ← Nat.mul_assoc, Nat.mul_comm _ 2]

/-- No codeword has a bit too many. -/
theorem codes_fit {c : Nat → Nat} {most n x : Nat} (complete : Complete c most n) (h1 : 1 ≤ x) (h2 : x ≤ most) : start c x + c x ≤ 2 ^ x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have upTo : filled c most (y + 1) = (start c (y + 1) + c (y + 1)) * 2 ^ (most - (y + 1)) := by
    simp only [filled]; rw [start_filled c most y h2, ← Nat.add_mul]
  have all := filled_grows c most h2
  rw [upTo, complete.full, show 2 ^ most = 2 ^ (y + 1) * 2 ^ (most - (y + 1)) by rw [← Nat.pow_add]; congr 1; omega] at all
  exact Nat.le_of_mul_le_mul_right all (Nat.two_pow_pos _)

/-! ## The table is one that the format allows -/

theorem table_names (s l : Nat → Nat) (n : Nat) : (tableOf s l n).map Prod.fst = (List.range' 0 n).map s := by
  simp only [tableOf, List.map_map, Function.comp_def]

theorem two_rows (s l : Nat → Nat) (m : Nat) : ∃ rest, tableOf s l (m + 2) = (s 0, l 0) :: (s 1, l 1) :: rest :=
  ⟨_, by simp only [tableOf, List.range'_succ, List.map_cons]; rfl⟩

theorem valid_table {k : Kind} {s l c : Nat → Nat} {n size : Nat} (web : k = .webp ∨ k = .webpLengths) (two : 2 ≤ n) (order : ∀ p q, p < q → q < n → s p < s q)
    (inside : ∀ p < n, s p < size) (long : ∀ p < n, 1 ≤ l p ∧ l p ≤ k.limit) (counts : ∀ x, 1 ≤ x → x ≤ k.limit → tally l x n = c x) (complete : Complete c k.limit n) :
    valid k size (tableOf s l n) = true := by
  have other : k ≠ .jpeg := by rcases web with rfl | rfl <;> decide
  have less : ((List.range' 0 n).map s).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 0) (n := n))
    intro a b _ hb h
    exact order a b h (by have := List.mem_range'_1.mp hb; omega)
  have full' : full k (tableOf s l n) = true := by
    have sum := space_filled (s := s) long
    rw [filled_same (d := c) counts, complete.full] at sum
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨rest, rows⟩ := two_rows s l m
    rw [rows] at sum ⊢
    simp only [full, sum, decide_true]
  simp only [valid, other, if_false, table_names, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨List.all_eq_true.mpr fun row mem => ?_, less.imp fun h => Nat.ne_of_lt h⟩, (List.mergeSort_of_pairwise (less.imp fun h => ?_)).symm, full'⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    have lt : p < n := by have := List.mem_range'_1.mp hp; omega
    simp only [inside p lt, (long p lt).1, (long p lt).2, decide_true, Bool.and_self]
  · simp only [decide_eq_true_eq]; exact Nat.le_of_lt h

/-! ## Reading -/

/-- **There is a tree for these lengths, and from the bits of each codeword it leads to the symbol.** An entry of `codes` has the
codeword in its lower half. -/
theorem code_back {k : Kind} {s l c codes : Nat → Nat} {n size : Nat} (web : k = .webp ∨ k = .webpLengths) (two : 2 ≤ n) (order : ∀ p q, p < q → q < n → s p < s q)
    (inside : ∀ p < n, s p < size) (long : ∀ p < n, 1 ≤ l p ∧ l p ≤ k.limit) (counts : ∀ x, 1 ≤ x → x ≤ k.limit → tally l x n = c x) (complete : Complete c k.limit n)
    (entries : ∀ p < n, codes (s p) = ordered (start c (l p) + tally l (l p) p) (l p)) :
    ∃ code, Vp8l.codeOf (listed size (tableOf s l n)).toList = .ok code ∧ ∀ p < n, ∀ (f : File) (i : Nat),
      (∀ j < l p, lowBit f (i + j) = .ok ((codes (s p) &&& 65535).testBit j).toNat) → code.read f i = .ok (s p, i + l p) := by
  have v := valid_table (size := size) web two order inside long counts complete
  have format : k.format = .webp := by rcases web with rfl | rfl <;> rfl
  have limit : k.limit ≤ 15 := by rcases web with rfl | rfl <;> decide
  have distinct : ∀ p q, 0 ≤ p → p < q → q < 0 + n → s p ≠ s q := fun p q _ a b => Nat.ne_of_lt (order p q a (by omega))
  cases tree : Vp8l.codeOf (listed size (tableOf s l n)).toList with
  | error e =>
    have ok := canonical _ _ _ v
    simp only [agrees, format, specified, tree, Bool.and_eq_true] at ok
    exact absurd ok.2 (by simp [Except.toOption])
  | ok code =>
    refine ⟨code, rfl, fun p lt f i bits => ?_⟩
    have has : (tableOf s l n).lookup (s p) = some (l p) := lookup_range s l n 0 distinct p (Nat.zero_le _) (by omega)
    have found := read_code (a := ⟨k, size, tableOf s l n, fun _ => 0⟩) (s := s p) format v (by rw [has]; rfl)
    obtain ⟨w, entry, reads⟩ := found
    -- The codeword in the definition of the writer
    have named : (number .webp (tableOf s l n)).lookup (s p) = some ⟨l p, reverseBits (first (tableOf s l n) (l p) + tally l (l p) p) (l p)⟩ := by
      have plain : number .webp (tableOf s l n) = (assign (first (tableOf s l n)) (tableOf s l n)).map (storeCode .webp) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨rest, rows⟩ := two_rows s l m
        rw [rows]; rfl
      rw [plain, show assign (first (tableOf s l n)) (tableOf s l n) = _ from assigned s l n 0 _, List.map_map]
      have := lookup_range s (fun p => (⟨l p, reverseBits (first (tableOf s l n) (l p) + tally l (l p) p) (l p)⟩ : Word)) n 0 distinct p (Nat.zero_le _) (by omega)
      rw [← this]
      congr 1
    rw [named, Option.some.injEq] at entry
    have same : codes (s p) &&& 65535 = reverseBits (first (tableOf s l n) (l p) + tally l (l p) p) (l p) := by
      have := codes_fit complete (long p lt).1 (long p lt).2
      have := counts (l p) (long p lt).1 (long p lt).2
      have := tally_less (z := l) (x := l p) lt rfl
      rw [entries p lt, ordered_value (by omega) (Nat.le_trans (long p lt).2 limit)]
      rw [start_first (c := c) (table := tableOf s l n) (k := l p) (fun x a b => by rw [count_tally]; exact (counts x a (by have := (long p lt).2; omega)).symm) _ (Nat.le_refl _)]
    have fed : Feeds .webp f i (w.bits .webp) := by
      intro j b hb
      subst entry
      simp only [Word.bits, show (Format.webp = Format.jpeg) = False by simp, if_false] at hb
      obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp hb
      have hj' : j < l p := by simpa using hj
      have e' : (reverseBits (first (tableOf s l n) (l p) + tally l (l p) p) (l p)).testBit j = b := by simpa using e
      show lowBit f (i + j) = _
      rw [bits j hj', same, e']
    have done := reads f i fed
    simp only [Alphabet.read, format, tree] at done
    rw [bits_length] at done
    subst entry
    exact done

end Kotsubu.Spec.Writer.Followed
