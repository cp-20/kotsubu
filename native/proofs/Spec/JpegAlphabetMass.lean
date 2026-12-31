import Spec.JpegWeights
import Spec.JpegLengths

/-! # Mass of an entire JPEG alphabet

The same kind cannot contribute to two different symbols in
one selected table. Count over the slots first, then over the
distinct rows emitted by use_code. Their total cannot exceed
the number of tokens, even after either trial merge. This bound
applies to all parents of the Huffman tree. -/

namespace Kotsubu.Spec.Jpeg.AlphabetMass
open KindsFollowed HeaderNames Writer _root_.Kotsubu.Spec.Jpeg.Weights

def contributesTo (s : Scan) (c x i : Nat) :=
  (current s i).code == c && (current s i).symbol == x

def subtotal (s : Scan) (c : Nat) (slots : List Nat) (x : Nat) :=
  Weights.total s.count ((slots.filter (contributesTo s c x)).map s.kind)

def occurrences (s : Scan) (c : Nat) := subtotal s c (List.range s.n)

theorem amount_eq (s : Scan) (m : Meaning) :
    occurrences s m.code m.symbol = amount s m := rfl

private theorem slot (s : Scan) (c i : Nat) (js : List Nat) (x : Nat) :
    subtotal s c (i :: js) x = subtotal s c js x +
      if (current s i).code = c ∧ (current s i).symbol = x then s.count (s.kind i) else 0 := by
  unfold subtotal
  rw [List.filter_cons]
  by_cases take : (current s i).code = c ∧ (current s i).symbol = x
  · have use : contributesTo s c x i = true := by simp [contributesTo, take.1, take.2]
    simp [use, take, Weights.total, Nat.add_comm]
  · have skip : contributesTo s c x i = false := by
      exact Bool.eq_false_iff.mpr (by simpa [contributesTo] using take)
    simp [skip, take]

theorem one_slot (s : Scan) (c i : Nat) (js rows : List Nat) (once : rows.Nodup) :
    (rows.map (subtotal s c (i :: js))).sum = (rows.map (subtotal s c js)).sum +
      if (current s i).code = c ∧ (current s i).symbol ∈ rows then s.count (s.kind i) else 0 := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp once
    simp only [List.map_cons, List.sum_cons, slot, ih tail, List.mem_cons]
    by_cases name : (current s i).symbol = x
    · rw [name]
      simp [absent]
      omega
    · simp [name]
      omega

theorem distributed (s : Scan) (c : Nat) (slots rows : List Nat) (once : rows.Nodup) :
    (rows.map (subtotal s c slots)).sum ≤ Weights.total s.count (slots.map s.kind) := by
  induction slots with
  | nil =>
    have zero (xs : List Nat) : (xs.map (subtotal s c [])).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [zero]; exact Nat.le_refl _
  | cons i js ih =>
    rw [one_slot _ _ _ _ _ once, List.map_cons, Weights.total]
    split <;> omega

theorem bounded {s : Scan} {tokens rows : List Nat}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value)
    (c : Nat) (once : rows.Nodup) :
    (rows.map (occurrences s c)).sum ≤ tokens.length := by
  have whole := weight h room listed (fun _ => true)
  have all : Weights.selected s.n s.kind (fun _ => true) = (List.range s.n).map s.kind := by
    unfold Weights.selected
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  rw [all] at whole
  exact Nat.le_trans (distributed _ _ _ _ once) whole

/-- The low 32 bits stored next to each symbol of the list. -/
def frequency (s : Scan) (c x : Nat) := occurrences s c x % 2 ^ 32

theorem exact_frequencies {s : Scan} {tokens}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value)
    (c : Nat) : frequency s c = occurrences s c := by
  funext x
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (weight h room listed (contributesTo s c x)) room)

/-- Every emitted row came from a used slot of the selected
    table. Each slot with a nonzero count must find its name
    unless all 256 possible names are already present. -/
structure Listed (s : Scan) (c : Nat) (rows : List Nat) : Prop where
  once : rows.Nodup
  bytes : ∀ x ∈ rows, x < 256
  few : rows.length ≤ 256
  source : ∀ x ∈ rows, ∃ i, i < s.n ∧ (current s i).code = c ∧ (current s i).symbol = x
  has : ∀ i, i < s.n → (current s i).code = c →
    frequency s c (current s i).symbol ≠ 0 → (current s i).symbol ∈ rows ∨ rows.length = 256

theorem positive {s : Scan} {tokens c rows}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (book : Listed s c rows) :
    ∀ x ∈ rows, 0 < frequency s c x := by
  intro x member
  obtain ⟨i, inside, eq, symbol⟩ := book.source x member
  rw [exact_frequencies h room listed, ← eq, ← symbol, amount_eq]
  exact Nat.lt_of_lt_of_le (Kinds.used listed i inside).2.1 (enough s i inside)

theorem built {s : Scan} {tokens c rows table}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (book : Listed s c rows)
    (packed : Lengths.Built rows (frequency s c) table) :
    valid .jpeg 256 table ∧ tracked rows (table.map Prod.fst) := by
  have small : (rows.map (frequency s c)).sum < 2 ^ 32 := by
    rw [exact_frequencies h room listed]
    exact Nat.lt_of_le_of_lt (bounded h room listed c book.once) room
  exact Lengths.made book.once book.bytes (positive h room listed book) small book.few packed

/-- A raw field needs no table. For a coded kind retain the
    construction and assignment records of the selected table. -/
def written (s : Scan) (m : Meaning) : Prop :=
  if m.code = 4 then m.plain ≤ 16 else
    m.code < 4 ∧ m.symbol < 256 ∧ m.plain ≤ 14 ∧
    ∃ rows a, s.tables[m.code]? = some a ∧ a.size = 256 ∧ Listed s m.code rows ∧
      Lengths.Built rows (frequency s m.code) a.table ∧ Assigned .jpeg a.table (s.output m.code)

theorem observed_entry {s : Scan} {tokens i}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (inside : i < s.n)
    (record : written s (current s i)) : observed s (current s i) := by
  unfold written at record
  unfold observed
  split at record
  next raw => simp [raw, record]
  next coded =>
    rw [ite_eq_right coded]
    obtain ⟨number, byte, width, rows, a, here, size, book, packed, assigned⟩ := record
    obtain ⟨validTable, kept⟩ := built h room listed book packed
    rw [← size] at validTable
    exact ⟨number, byte, width, rows, a, here, book.once, book.bytes, book.has i inside rfl,
      kept, validTable, assigned⟩

theorem checked {s : Scan} {items : List Input}
    (h : Counted (items.map Input.kind) s.count) (room : items.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value)
    (codes : ∀ i, i < s.n → written s (current s i))
    (layout : ∀ t ∈ items, t.kind < 512 ∧ t.meaning.code < 5 ∧
      t.meaning.plain ≤ Passes.shift s.mode ∧ t.payload < 2 ^ t.meaning.plain ∧
      Kinds.means s.mode t.kind t.meaning.code t.meaning.symbol t.meaning.plain) :
    s.checked items := by
  apply Weights.checked h room listed _ layout
  have len : (items.map Input.kind).length < 2 ^ 32 := by simpa
  exact fun i inside => observed_entry h len listed inside (codes i inside)

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.amount_eq' does not depend on any axioms -/
#guard_msgs in #print axioms amount_eq

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.one_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_slot

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.distributed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms distributed

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.exact_frequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exact_frequencies

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms built

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.observed_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms observed_entry

/-- info: 'Kotsubu.Spec.Jpeg.AlphabetMass.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

end Kotsubu.Spec.Jpeg.AlphabetMass
