import Spec.JpegHeaderRows
import Spec.JpegNumbered
import Spec.JpegAlphabetMass

/-! # The JPEG tables actually used by a scan

Keep the insertion positions, the two queues with parent indices,
the counter updates, the last occupied row and the watched writes
of number_codes. No property of a numbered code or of the final
table is required as input. Tables unused by this scan may retain
the previous header. -/

namespace Kotsubu.Spec.Jpeg.Construction
open KindsFollowed HeaderNames Writer _root_.Kotsubu.Spec.Jpeg.Weights
open _root_.Kotsubu.Spec.Jpeg.AlphabetMass

def made (rows : List Nat) (count : Nat → Nat) (table : Table) :=
  ∃ words up sums last a b depth r t d,
    Insertion.Moved (rows.map (Insertion.word count)) words ∧
    Joined.Run up sums (Insertion.weights words) (last + 1) ⟨[], [.join last a b]⟩ ∧
    Parents.Reverse up depth last ∧
    Parents.Count (Parents.row up depth) (List.range ((Insertion.weights words).length + 1)) r ∧
    Histogram.Walk 63 r t ∧ Lengths.Last t d ∧ table = HeaderRows.header words t d

theorem sorted {rows : List Nat} {count : Nat → Nat} {table : Table}
    (byte : ∀ s ∈ rows, s < 256) (nz : ∀ s ∈ rows, 0 < count s)
    (small : (rows.map count).sum < 2 ^ 32) (few : rows.length ≤ 256)
    (record : made rows count table) : Lengths.Built rows count table := by
  obtain ⟨words, up, sums, last, a, b, depth, r, t, d, moved, run, back, counted, walk, top, paired⟩ :=
    record
  obtain ⟨order, pos, total, limit, _⟩ := Insertion.ready byte nz small few moved
  obtain ⟨joined, counts⟩ := Joined.agree order pos total limit run back counted
  obtain ⟨names, widths⟩ := HeaderRows.arrays order pos total limit joined counts walk top
  rw [← paired] at names widths
  refine ⟨⟨words, Parents.tree a, Parents.tree b, r, t, d, moved, joined, counts, walk, ?_, names⟩, ?_⟩
  · rw [widths]
    exact HeaderRows.bytes top
  · rw [widths]
    exact HeaderRows.ordered _ _

def selected (s : Scan) (c : Nat) :=
  ∃ rows a, s.tables[c]? = some a ∧ a.kind = .jpeg ∧ a.size = 256 ∧ Listed s c rows ∧
    made rows (AlphabetMass.frequency s c) a.table ∧ Numbered.matchesTable a.table (s.output c)

def passes (s : Scan) := ∀ i, i < s.n → (current s i).code < 4 → selected s (current s i).code

theorem numbered {s : Scan} {tokens c}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (record : selected s c) :
    ∃ rows a, s.tables[c]? = some a ∧ a.kind = .jpeg ∧ a.size = 256 ∧ Listed s c rows ∧
      Lengths.Built rows (AlphabetMass.frequency s c) a.table ∧ valid .jpeg 256 a.table ∧
      Assigned .jpeg a.table (s.output c) := by
  obtain ⟨rows, a, here, format, size, book, construction, kept⟩ := record
  have small : (rows.map (AlphabetMass.frequency s c)).sum < 2 ^ 32 := by
    rw [exact_frequencies h room listed]
    exact Nat.lt_of_le_of_lt (AlphabetMass.bounded h room listed c book.once) room
  have built := sorted book.bytes (positive h room listed book) small book.few construction
  have validTable := (AlphabetMass.built h room listed book built).1
  exact ⟨rows, a, here, format, size, book, built, validTable, Numbered.assigned validTable kept⟩

def layout (s : Scan) (t : Input) :=
  t.kind < 512 ∧ t.meaning.code < 5 ∧ t.meaning.symbol < 256 ∧
  t.meaning.plain ≤ Passes.shift s.mode ∧ t.payload < 2 ^ t.meaning.plain ∧
  t.meaning.plain ≤ (if t.meaning.code = 4 then 16 else 14) ∧
  Kinds.means s.mode t.kind t.meaning.code t.meaning.symbol t.meaning.plain

theorem choice (dc ac : Bool) (m : Meaning) (code : m.code < 5) :
    (Sharing.chosen dc ac m).code < 5 ∧ ((Sharing.chosen dc ac m).code = 4 ↔ m.code = 4) := by
  unfold Sharing.chosen
  split <;> simp_all <;> split <;> simp_all

theorem legal {s : Scan} {items : List Input}
    (h : Counted (items.map Input.kind) s.count) (room : items.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (records : passes s)
    (t : Input) (member : t ∈ items) (shape : layout s t) :
    s.legal t ∧ ((s.item t).meaning.code < 4 →
      ∃ a, s.tables[(s.item t).meaning.code]? = some a ∧ a.kind = .jpeg) := by
  obtain ⟨small, number, byte, width, payload, limit, exactMeaning⟩ := shape
  have len : (items.map Input.kind).length < 2 ^ 32 := by simpa
  have used := (Tally.present (batches h) len _ small).2.mpr (List.mem_map.mpr ⟨t, member, rfl⟩)
  obtain ⟨i, inside, index, meaning, _⟩ := (Kinds.lookup listed _ small).1 used
  have same : s.value i = t.meaning := (exactMeaning _).mp meaning
  have chosen : current s i = (s.item t).meaning := by rw [current, same]; rfl
  have code := choice s.dc s.ac t.meaning number
  have fields := Sharing.fields s.dc s.ac t.meaning
  change (s.item t).meaning.code < 5 ∧ ((s.item t).meaning.code = 4 ↔ _) at code
  change (s.item t).meaning.symbol = _ ∧ (s.item t).meaning.plain = _ at fields
  have madeIt : written s (s.item t).meaning ∧ ((s.item t).meaning.code < 4 →
      ∃ a, s.tables[(s.item t).meaning.code]? = some a ∧ a.kind = .jpeg) := by
    unfold written
    split
    next raw =>
      rw [ite_eq_left (code.2.mp raw)] at limit
      exact ⟨fields.2.symm ▸ limit, fun h => by omega⟩
    next codedKind =>
      have coded : (s.item t).meaning.code < 4 := by omega
      have selectedTable := records i inside (chosen ▸ coded)
      rw [chosen] at selectedTable
      obtain ⟨rows, a, here, format, size, book, built, _, assigned⟩ :=
        numbered h len listed selectedTable
      rw [ite_eq_right (mt code.2.mpr codedKind)] at limit
      exact ⟨⟨coded, fields.1.symm ▸ byte, fields.2.symm ▸ limit, rows, a, here, size, book,
        built, assigned⟩, fun _ => ⟨a, here, format⟩⟩
  have observed := observed_entry h len listed inside (chosen ▸ madeIt.1)
  have ready := Weights.header h len listed inside observed
  rw [chosen, index] at ready
  exact ⟨⟨small, number, width, payload, exactMeaning, ready⟩, madeIt.2⟩

theorem checked {s : Scan} {items : List Input}
    (h : Counted (items.map Input.kind) s.count) (room : items.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value) (records : passes s)
    (shape : ∀ t ∈ items, layout s t) :
    s.checked items ∧ ∀ t ∈ items, (s.item t).meaning.code < 4 →
      ∃ a, s.tables[(s.item t).meaning.code]? = some a ∧ a.kind = .jpeg := by
  have each := fun t ht => legal h room listed records t ht (shape t ht)
  exact ⟨⟨batches h, room, listed, fun t ht => (each t ht).1⟩, fun t ht => (each t ht).2⟩
/-- info: 'Kotsubu.Spec.Jpeg.Construction.sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sorted

/-- info: 'Kotsubu.Spec.Jpeg.Construction.numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms numbered

/-- info: 'Kotsubu.Spec.Jpeg.Construction.choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms choice

/-- info: 'Kotsubu.Spec.Jpeg.Construction.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legal

/-- info: 'Kotsubu.Spec.Jpeg.Construction.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

end Kotsubu.Spec.Jpeg.Construction
