import Spec.WriterCodes

/-! # Numbering the codes, one length at a time

The writer takes symbols in header order, advancing one of several counters.
A reader takes all the symbols with one length before going on to the next.
Advancing the counter for length n has no effect on any other row. -/

namespace Kotsubu.Spec.Writer

def symbols (table : Table) (n : Nat) : List Nat :=
  (table.filter (fun p => p.2 == n)).map Prod.fst

def rows (table : Table) (start width : Nat) : List (List Nat) :=
  (List.range' start width).map (symbols table)

def consecutive (n x : Nat) (row : List Nat) : List Entry :=
  row.mapIdx fun j s => (n, x + j, s)

def series (n x : Nat) : List (List Nat) → List Entry
  | [] => []
  | row :: rest =>
    consecutive n x row ++ series (n + 1) (2 * (x + row.length)) rest

def labels (n : Nat) : List (List Nat) → List (Nat × Nat)
  | [] => []
  | row :: rest => row.map (n, ·) ++ labels (n + 1) rest

theorem symbols_length (table : Table) (n : Nat) :
    (symbols table n).length = (table.map Prod.snd).count n := by
  simp [symbols, List.count_eq_countP, List.countP_eq_length_filter, List.filter_map,
    Function.comp_def]

@[simp] theorem rows_succ (table : Table) (start width : Nat) :
    rows table start (width + 1) = symbols table start :: rows table (start + 1) width := by
  simp [rows, List.range'_succ]

@[simp] theorem rows_length (table : Table) (start width : Nat) :
    (rows table start width).length = width := by simp [rows]

@[simp] theorem consecutive_cons (n x s : Nat) (row : List Nat) :
    consecutive n x (s :: row) = (n, x, s) :: consecutive n (x + 1) row := by
  simp [consecutive, List.mapIdx_cons, Nat.add_assoc, Nat.add_comm 1]

theorem assign_labels (next : Nat → Nat) (table : Table) :
    (assign next table).map (fun (n, _, s) => (n, s)) = table.map Prod.swap := by
  induction table generalizing next with
  | nil => rfl
  | cons p rest ih => simp [assign, ih, Prod.swap]

private theorem put_in_row {keys : List Nat} {n : Nat} {e : Entry}
    (unique : keys.Nodup) (present : n ∈ keys) (old new : Nat → List Entry)
    (hit : new n = e :: old n) (miss : ∀ i, i ≠ n → new i = old i) :
    (e :: keys.flatMap old).Perm (keys.flatMap new) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem present
  have same (l : List Nat) (h : n ∉ l) : l.flatMap new = l.flatMap old := by
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun i hi => miss i (by rintro rfl; contradiction))
  obtain ⟨_, h, disjoint⟩ := List.nodup_append.mp unique
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    same left (fun h => disjoint n h n (by simp) rfl), same right (List.nodup_cons.mp h).1,
    hit, List.cons_append]
  exact List.perm_middle.symm

private theorem assign_rows (keys : List Nat) (unique : keys.Nodup) (next : Nat → Nat)
    (table : Table) (inside : ∀ p ∈ table, p.2 ∈ keys) :
    (assign next table).Perm (keys.flatMap fun i => consecutive i (next i) (symbols table i)) := by
  induction table generalizing next with
  | nil =>
    rw [show keys.flatMap (fun i => consecutive i (next i) (symbols [] i)) = [] from
      List.flatMap_eq_nil_iff.mpr (by intros; rfl)]
    exact .nil
  | cons p table ih =>
    obtain ⟨s, n⟩ := p
    rw [assign]
    refine (List.Perm.cons _ (ih _ (fun p h => inside p (by simp [h])))).trans ?_
    refine put_in_row (n := n) unique (inside (s, n) (by simp)) _ _ ?_ ?_
    · simp [symbols]
    · intro i hi
      simp [symbols, hi, Ne.symm hi]

private theorem series_rows (table : Table) (n width : Nat) (hn : 1 ≤ n) :
    series n (first table n) (rows table n width) =
      (List.range' n width).flatMap (fun i => consecutive i (first table i) (symbols table i)) := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    have step : first table (n + 1) = 2 * (first table n + (symbols table n).length) := by
      cases n with
      | zero => omega
      | succ n => rw [first, symbols_length]
    rw [rows_succ, List.range'_succ, List.flatMap_cons, series, ← step, ih _ (by omega)]

theorem assign_perm {table : Table} {width : Nat}
    (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ width) :
    (assign (first table) table).Perm (series 1 0 (rows table 1 width)) := by
  rw [show 0 = first table 1 from rfl, series_rows _ _ _ (by decide)]
  refine assign_rows _ (List.nodup_range' ..) _ _ ?_
  intro p h
  obtain ⟨pos, le⟩ := inside p h
  exact List.mem_range'.mpr ⟨p.2 - 1, by omega, by omega⟩

theorem series_labels (n x : Nat) (rs : List (List Nat)) :
    (series n x rs).map (fun (d, _, s) => (d, s)) = labels n rs := by
  induction rs generalizing n x with
  | nil => rfl
  | cons row rest ih =>
    rw [series, labels, List.map_append, ih]
    suffices (consecutive n x row).map (fun (d, _, s) => (d, s)) = row.map (n, ·) by rw [this]
    clear ih
    induction row generalizing x with
    | nil => rfl
    | cons s row ih => rw [consecutive_cons, List.map_cons, ih, List.map_cons]

theorem labels_perm {table : Table} {width : Nat}
    (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ width) :
    (table.map Prod.swap).Perm (labels 1 (rows table 1 width)) := by
  have h := (assign_perm inside).map (fun (d, _, s) => (d, s))
  rwa [assign_labels, series_labels] at h

end Kotsubu.Spec.Writer
