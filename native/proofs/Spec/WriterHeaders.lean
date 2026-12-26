import Spec.WriterRows

/-! # The rows of a table as the three readers see them -/

namespace Kotsubu.Spec.Writer

theorem sorted_of_merge {l : List Nat} (h : l = l.mergeSort) : l.Pairwise (· ≤ ·) := by
  rw [h]
  have H := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l
  simpa using H

/-- For deflate and WebP, all symbols are listed in increasing order. -/
structure InOrder (size : Nat) (table : Table) : Prop where
  fits : ∀ p ∈ table, p.1 < size
  unique : (table.map Prod.fst).Nodup
  sorted : (table.map Prod.fst).Pairwise (· ≤ ·)

theorem mem_of_lookup {α : Type} {s : Nat} {v : α} {l : List (Nat × α)}
    (h : l.lookup s = some v) : (s, v) ∈ l := by
  obtain ⟨a, b, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem lookup_of_mem {α : Type} {table : List (Nat × α)} {s : Nat} {n : α}
    (u : (table.map Prod.fst).Nodup) (h : (s, n) ∈ table) : table.lookup s = some n := by
  induction table with
  | nil => simp at h
  | cons p table ih =>
    obtain ⟨t, d⟩ := p
    rw [List.map_cons, List.nodup_cons] at u
    rcases List.mem_cons.mp h with e | m
    · cases e
      simp
    · have ne : s ≠ t := by
        rintro rfl
        exact u.1 (List.mem_map.mpr ⟨(s, n), m, rfl⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, ih u.2 m]

private def lengthAt (table : Table) (s : Nat) := (table.lookup s).getD 0

private theorem filtered {size : Nat} {table : Table} (order : InOrder size table)
    (n : Nat) (hn : 1 ≤ n) :
    ((List.range size).filter fun s => lengthAt table s == n) = symbols table n := by
  have left := List.pairwise_lt_range (n := size) |>.filter (fun s => lengthAt table s == n)
  have right : (symbols table n).Pairwise (· < ·) := by
    rw [symbols, List.pairwise_map]
    apply List.Pairwise.filter
    apply (List.pairwise_map (f := Prod.fst) (R := (· < ·))).mp
    exact (order.sorted.and order.unique).imp fun h => Nat.lt_of_le_of_ne h.1 h.2
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (by intros; omega) left right
  apply (List.perm_ext_iff_of_nodup (left.imp fun h => Nat.ne_of_lt h)
    (right.imp fun h => Nat.ne_of_lt h)).mpr
  intro s
  have mem : s ∈ symbols table n ↔ (s, n) ∈ table := by
    simp [symbols, List.mem_map, List.mem_filter]
  rw [mem, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨_, h⟩
    unfold lengthAt at h
    cases e : table.lookup s with
    | none => simp [e] at h; omega
    | some v =>
      simp [e] at h
      subst v
      exact mem_of_lookup e
  · intro h
    exact ⟨order.fits _ h, by simp [lengthAt, lookup_of_mem order.unique h]⟩

def intervals (x : Nat) : List (List Nat) → Deflate.Codes
  | [] => []
  | row :: rest => (x, row.toArray) :: intervals (2 * (x + row.length)) rest

private theorem deflate_row {size : Nat} {table : Table} (order : InOrder size table)
    (n : Nat) (hn : 1 ≤ n) :
    ((Array.range (listed size table).size).filter fun s =>
      (listed size table)[s]! == n) = (symbols table n).toArray := by
  rw [← Array.toList_inj, Array.toList_filter, Array.toList_range, List.toList_toArray,
    ← filtered order n hn, show (listed size table).size = size by simp [listed]]
  apply List.filter_congr
  intro s hs
  rw [getElem!_pos _ _ (by simpa [listed] using hs)]
  simp [listed, lengthAt]

private theorem codes_from {size : Nat} {table : Table} (order : InOrder size table)
    (n x width : Nat) (hn : 1 ≤ n) :
    Deflate.codesFrom (listed size table) n x width = intervals x (rows table n width) := by
  induction width generalizing n x with
  | zero => rfl
  | succ width ih =>
    simp only [Deflate.codesFrom, deflate_row order n hn, List.size_toArray, rows_succ, intervals]
    rw [ih _ _ (by omega)]

theorem deflate_rows {size : Nat} {table : Table} (order : InOrder size table) :
    Deflate.codes (listed size table) = intervals 0 (rows table 1 15) :=
  codes_from order 1 0 15 (by decide)

private theorem webp_row {size : Nat} {table : Table} (order : InOrder size table)
    (n : Nat) (hn : 1 ≤ n) :
    ((listed size table).toList.zipIdx.filter fun (d, _) => d = n) =
      (symbols table n).map (n, ·) := by
  have zipped : (listed size table).toList.zipIdx =
      (List.range size).map (fun s => (lengthAt table s, s)) := by
    apply List.ext_getElem <;> simp [listed, lengthAt]
  rw [zipped, List.filter_map, ← filtered order n hn]
  have eq : ((fun p : Nat × Nat => decide (p.1 = n)) ∘ fun s => (lengthAt table s, s)) =
      fun s => lengthAt table s == n := by funext s; apply Bool.eq_iff_iff.mpr; simp
  rw [eq]
  apply List.map_congr_left
  intro s h
  rw [beq_iff_eq.mp (List.mem_filter.mp h).2]

private theorem webp_rows_from {size : Nat} {table : Table} (order : InOrder size table)
    (n width : Nat) (hn : 1 ≤ n) :
    ((List.range width).flatMap fun i =>
      (listed size table).toList.zipIdx.filter fun (d, _) => d = i + n) =
      labels n (rows table n width) := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, Nat.zero_add,
      webp_row order _ hn, rows_succ, labels]
    simp only [Nat.succ_add]
    exact congrArg (_ ++ ·) (ih (n + 1) (by omega))

theorem webp_rows {size : Nat} {table : Table} (order : InOrder size table) :
    Vp8l.leaves (listed size table).toList = labels 1 (rows table 1 15) :=
  webp_rows_from order 1 15 (by decide)

/-- In a DHT segment symbols of the same length are consecutive but need
    not be in increasing order. Keep their order, including ties. -/
private theorem in_huffval_order {keys : List Nat} (ordered : keys.Pairwise (· < ·))
    {table : Table} (inside : ∀ p ∈ table, p.2 ∈ keys)
    (orderedLengths : (table.map Prod.snd).Pairwise (· ≤ ·)) :
    keys.flatMap (symbols table) = table.map Prod.fst := by
  induction table with
  | nil => exact List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  | cons p table ih =>
    obtain ⟨s, n⟩ := p
    rw [List.map_cons, List.pairwise_cons] at orderedLengths
    rw [List.map_cons, ← ih (fun p h => inside p (by simp [h])) orderedLengths.2]
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (inside (s, n) (by simp))
    obtain ⟨_, h, before⟩ := List.pairwise_append.mp ordered
    have empty (t : Table) (ht : ∀ p ∈ t, n ≤ p.2) : left.flatMap (symbols t) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      have lt := before i hi n (by simp)
      have : (t.filter (fun p => p.2 == i)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        exact fun e => Nat.ne_of_gt (Nat.lt_of_lt_of_le lt (ht p hp)) (beq_iff_eq.mp e)
      simp [symbols, this]
    have tail : ∀ p ∈ table, n ≤ p.2 := by
      intro p hp
      exact orderedLengths.1 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have right_eq : right.flatMap (symbols ((s, n) :: table)) = right.flatMap (symbols table) := by
      rw [List.flatMap_def, List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i hi
      have ne := Nat.ne_of_lt ((List.pairwise_cons.mp h).1 i hi)
      simp [symbols, ne]
    have all : ∀ p ∈ (s, n) :: table, n ≤ p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact Nat.le_refl _
      · exact tail _ hm
    rw [List.flatMap_append, List.flatMap_append, empty _ all, empty _ tail, List.flatMap_cons,
      List.flatMap_cons, right_eq]
    simp [symbols]

def jpegTable (rs : List (List Nat)) : Jpeg.Code where
  counts := rs.map List.length
  values := rs.flatten.toArray

theorem jpeg_rows {table : Table} (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ 16)
    (ordered : (table.map Prod.snd).Pairwise (· ≤ ·)) :
    dht table = jpegTable (rows table 1 16) := by
  have h : ∀ p ∈ table, p.2 ∈ List.range' 1 16 := by
    intro p hp
    have := inside p hp
    exact List.mem_range'.mpr ⟨p.2 - 1, by omega, by omega⟩
  have values := in_huffval_order (List.pairwise_lt_range' ..) h ordered
  simp [dht, jpegTable, rows, Function.comp_def, symbols_length, ← List.flatMap_def, values]

private theorem jpeg_row (n x : Nat) (row : List Nat) :
    (((List.range row.length).map fun j => (n, x + j)).zip row).map
      (fun ((d, v), s) => (d, v, s)) = consecutive n x row := by
  apply List.ext_getElem <;> simp [consecutive]

private theorem jpeg_codes (n x : Nat) (rs : List (List Nat)) :
    ((Jpeg.codes n x (rs.map List.length)).zip rs.flatten).map
      (fun ((d, v), s) => (d, v, s)) = series n x rs := by
  induction rs generalizing n x with
  | nil => rfl
  | cons row rest ih =>
    rw [List.map_cons, List.flatten_cons, Jpeg.codes, List.zip_append (by simp), List.map_append,
      jpeg_row, ih, series]

theorem jpeg_all (rs : List (List Nat)) : (jpegTable rs).all = series 1 0 rs := by
  simp only [Jpeg.Code.all, jpegTable, List.toList_toArray]
  exact jpeg_codes ..

end Kotsubu.Spec.Writer
