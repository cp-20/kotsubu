import Spec.PngOrder
import Spec.PngRuns

/-! # The rows and pixels of a run

The reader in PngRuns.lean makes its rows and pixels with the programs in C. They are those of the machine in
PngReading.lean, and the colors of `Info.paint`. -/

namespace Kotsubu.Spec.Png.Runs

open Places RowFollowed ReadFacts

/- ---- Rows ---- -/

theorem push_get (a : ByteArray) (b : UInt8) (k : Nat) : (a.push b).get! k = if k = a.size then b else a.get! k := Streams.get_push a b k

/-- A row that png_row_restored() makes is the one of the definition. -/
theorem restored_row {filter step : Nat} (raw above : File) (known : filter ≤ 4) (some : 0 < step) :
    restoredRow filter step raw above = unfilter filter step raw above := by
  let byte (row : File) (k : Nat) : UInt8 :=
    let left (bytes : File) : Nat := if k < step then 0 else (bytes.get! (k - step)).toNat
    (pngRowRestored default default filter (raw.get! k).toNat (left row) (above.get! k).toNat (left above)).toUInt8
  have same (row : File) (k : Nat) : byte row k = restoredByte filter step raw above row k := by
    have := restored_byte (any := default) (s := default) (step := step) (k := k) (raw := raw) (above := above) (row := row) known
    simp only [byte]
    rw [this]
    exact UInt8.toNat_inj.mp (Nat.mod_eq_of_lt (UInt8.toNat_lt _))
  have each (n : Nat) : let row := (List.range n).foldl (fun row k => row.push (byte row k)) ByteArray.empty
      row.size = n ∧ ∀ k, k < n → row.get! k = restoredByte filter step raw above row k := by
    induction n with
    | zero => exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (fun row k => row.push (byte row k)) ByteArray.empty = row at ih
      obtain ⟨size, all⟩ := ih
      refine ⟨by simp [size], fun k less => ?_⟩
      have old (j : Nat) (h : j < n) : (row.push (byte row n)).get! j = row.get! j := by rw [push_get, ite_eq_right (by omega)]
      rw [push_get, size, restoredByte_same (b := row) some fun j h => old j (by omega)]
      by_cases last : k = n
      · rw [ite_eq_left last, same, last]
      · rw [ite_eq_right last]; exact all k (by omega)
  obtain ⟨size, all⟩ := each raw.size
  exact (filter_statement filter step raw above _ some size).mpr all

/- ---- Pixels ---- -/

/-- What the chunks can say about the samples -/
structure Sound (i : Info) (samples : Nat) : Prop where
  kind : i.type = 0 ∧ samples = 1 ∧ i.depth ∈ [1, 2, 4, 8, 16] ∨ i.type = 2 ∧ samples = 3 ∧ i.depth ∈ [8, 16] ∨
    i.type = 3 ∧ samples = 1 ∧ i.depth ∈ [1, 2, 4, 8] ∨ i.type = 4 ∧ samples = 2 ∧ i.depth ∈ [8, 16] ∨ i.type = 6 ∧ samples = 4 ∧ i.depth ∈ [8, 16]
  /-- There is a table for a palette and for few levels of gray, and only there. -/
  entries : i.entries ≠ 0 ↔ i.type = 3 ∨ i.type = 0 ∧ i.depth < 8

theorem sample_less (row : File) {depth : Nat} (few : depth ≤ 16) (kind : depth ∈ [1, 2, 4, 8, 16]) (k : Nat) : sample row depth k < 2 ^ depth := by
  have a := (row.get! (2 * k)).toNat_lt; have b := (row.get! (2 * k + 1)).toNat_lt
  unfold sample
  split
  · next is => subst is; omega
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The reader stores the color of the definition for these samples and this table. -/
theorem stored_paint {p : Plan} (sound : Sound p.info p.samples) (row : File) (x : Nat) :
    stored p row x = p.info.paint (p.levels.getD (plainLevel p.info.depth)) ((List.range p.samples).map fun k => sample row p.info.depth (x * p.samples + k)) := by
  have depths : p.info.depth ∈ [1, 2, 4, 8, 16] := by
    have := sound.kind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
  unfold stored
  by_cases table : p.info.entries ≠ 0
  · -- A table has the color of each index.
    have one : p.samples = 1 := by have := sound.kind; have := sound.entries.mp table; omega
    have few : p.info.depth = 1 ∨ p.info.depth = 2 ∨ p.info.depth = 4 ∨ p.info.depth = 8 := by
      have := sound.kind; have := sound.entries.mp table
      simp only [List.mem_cons, List.not_mem_nil, or_false] at depths this ⊢; simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega
    simp only [table, ne_eq, not_false_eq_true, ite_true]
    rw [index_same few, one]
    simp only [Info.paint, table, ne_eq, not_false_eq_true, ite_true, List.range_one, List.map_cons, List.map_nil, List.headD_cons, Nat.mul_one, Nat.add_zero]
    have not16 : ¬p.info.depth = 16 := by rcases few with d | d | d | d <;> rw [d] <;> decide
    have level (v : UInt8) : (p.levels.map (· v.toNat)).getD v = p.levels.getD (plainLevel p.info.depth) v.toNat := by
      cases p.levels with
      | some levels => rfl
      | none =>
        simp only [Option.map_none, Option.getD_none, plainLevel, ite_eq_right not16]
        exact UInt8.toNat_inj.mp (Nat.mod_eq_of_lt v.toNat_lt).symm
    rw [level, level, level]
  · have none' : p.info.entries = 0 := by simpa using table
    have deep : p.info.depth = 8 ∨ p.info.depth = 16 := by
      have no : ¬(p.info.type = 3 ∨ p.info.type = 0 ∧ p.info.depth < 8) := fun h => table (sound.entries.mpr h)
      have kinds := sound.kind
      simp only [List.mem_cons, List.not_mem_nil, or_false] at kinds; omega
    simp only [none', ne_eq, not_true_eq_false, ite_false]
    have each (k : Nat) : (if p.info.depth = 16 then 256 * (row.get! (2 * (p.samples * x + k))).toNat + (row.get! (2 * (p.samples * x + k) + 1)).toNat
        else (row.get! (p.samples * x + k)).toNat) = sample row p.info.depth (x * p.samples + k) := by
      rw [Nat.mul_comm p.samples x]
      rcases deep with d | d <;> rw [d]
      · simp [(sample_bytes row (x * p.samples + k)).1]
      · simp [(sample_bytes row (x * p.samples + k)).2]
    simp only [each]
    have plain (k : Nat) : (pngRowLevel default default p.info.depth (sample row p.info.depth k)).toUInt8 = plainLevel p.info.depth (sample row p.info.depth k) := by
      have less := sample_less row (by omega) depths k
      rw [level_same (by rcases deep with d | d <;> rw [d] at less ⊢ <;> simpa using less)]
      exact UInt8.toNat_inj.mp (Nat.mod_eq_of_lt (UInt8.toNat_lt _))
    have level (k : Nat) : (p.levels.getD fun v => (pngRowLevel default default p.info.depth v).toUInt8) (sample row p.info.depth k) =
        p.levels.getD (plainLevel p.info.depth) (sample row p.info.depth k) := by
      cases p.levels with
      | some levels => rfl
      | none => exact plain k
    simp only [level, plain]
    generalize p.levels.getD (plainLevel p.info.depth) = f
    rcases sound.kind with ⟨t, n, _⟩ | ⟨t, n, _⟩ | ⟨t, _⟩ | ⟨t, n, _⟩ | ⟨t, n, _⟩
    · rw [t, n]; simp [Info.paint, none', t, pngRowWhich, List.range_succ]
    · rw [t, n]; simp [Info.paint, none', t, pngRowWhich, List.range_succ]
    · exact absurd (.inl t) fun h => table (sound.entries.mpr h)
    · rw [t, n]; simp [Info.paint, none', t, pngRowWhich, List.range_succ]
    · rw [t, n]; simp [Info.paint, none', t, pngRowWhich, List.range_succ]

/-- info: 'Kotsubu.Spec.Png.Runs.stored_paint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored_paint

end Kotsubu.Spec.Png.Runs
