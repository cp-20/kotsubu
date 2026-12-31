import Spec.JpegSent
import Spec.JpegKinds
import Spec.WriterNumbering

/-! # From used JPEG kinds to the bit reader

A slot carries the table, symbol and number of plain bits. The
table numbers here are those in force after any decision to merge.
One table can serve many slots. The raw slot has no numbered code.
The last step uses the reader's knowledge of the field lengths. -/

namespace Kotsubu.Spec.Jpeg.Issued
open Writer KindsFollowed

/-- The name of the symbol and its uncoded field, before packing. -/
structure Item where
  meaning : Meaning
  payload : Nat

def field (t : Item) : Word := ⟨t.meaning.plain, t.payload⟩

def request (t : Item) : Token :=
  ⟨if t.meaning.code = 4 then none else some (t.meaning.code, t.meaning.symbol), field t⟩

/-- The input of bits_of. A raw piece passes a zero. -/
def prefixOf (output : Nat → Nat → Nat) (t : Item) : Nat :=
  if t.meaning.code = 4 then 0 else output t.meaning.code t.meaning.symbol

def liftCode (storedCode n : Nat) : Nat :=
  (storedCode / 256 * 2 ^ n) * 256 + (storedCode % 256 + n)

def word (output : Nat → Nat → Nat) (t : Item) : Word :=
  Sent.sent (liftCode (prefixOf output t) t.meaning.plain) t.payload

/-- Table numbering is the one checked by number_codes. There
    can be up to sixteen raw bits. Coded pieces have room for up
    to fourteen bits even behind the longest code. -/
def ready (tables : Array Alphabet) (output : Nat → Nat → Nat) (t : Item) : Prop :=
  (field t).Clean ∧
  if t.meaning.code = 4 then t.meaning.plain ≤ 16 else
    t.meaning.code < 4 ∧ t.meaning.plain ≤ 14 ∧
    ∃ a, tables[t.meaning.code]? = some a ∧ valid .jpeg a.size a.table ∧
      Assigned .jpeg a.table (output t.meaning.code) ∧ (a.table.lookup t.meaning.symbol).isSome

private theorem bounds {size table symbol code} (v : valid .jpeg size table)
    (has : (number .jpeg table).lookup symbol = some code) :
    code.Clean ∧ 1 ≤ code.size ∧ code.size ≤ 16 := by
  have ok := canonical _ _ _ v
  simp only [agrees, Kind.format, Bool.and_eq_true, List.all_eq_true] at ok
  have clean : code.value < 2 ^ code.size := of_decide_eq_true (ok.1 _ (mem_of_lookup has))
  refine ⟨clean, ?_⟩
  have mem := mem_of_lookup has
  rw [show number .jpeg table = (assign (first table) table).map (storeCode .jpeg) by rfl] at mem
  obtain ⟨⟨n, x, s⟩, found, eq⟩ := List.mem_map.mp mem
  have named : (n, s) ∈ table.map Prod.swap := by
    rw [← assign_labels (first table)]
    exact List.mem_map.mpr ⟨(n, x, s), found, rfl⟩
  obtain ⟨⟨j, len⟩, there, same⟩ := List.mem_map.mp named
  simp [Prod.swap] at same
  simp [storeCode] at eq
  rw [← eq.2]
  change 1 ≤ n ∧ n ≤ 16
  rw [← same.1]
  exact (valid_jpeg v).1 _ there

theorem named {tables output t} (r : ready tables output t) :
    (word output t).Clean ∧ (word output t).size ≤ 30 ∧
    emit .jpeg (tables.map fun a => number .jpeg a.table) (request t) =
      some ((word output t).bits .jpeg) := by
  obtain ⟨plain, detail⟩ := r
  split at detail
  next raw =>
    let empty : Word := ⟨0, 0⟩
    have room : empty.size + (field t).size ≤ 30 := by simp [empty, field]; omega
    have delivered := Sent.delivered empty (field t) room (by unfold Word.Clean; decide) plain
    have entry : liftCode (prefixOf output t) t.meaning.plain = Sent.entry empty (field t).size := by
      simp [prefixOf, raw, liftCode, Sent.entry, empty, field]
    unfold word
    rw [entry]
    refine ⟨delivered.1, ?_, ?_⟩
    · change (Sent.sent _ (field t).value).size ≤ 30
      rw [Sent.joined empty (field t) room]
      exact room
    · rw [show t.payload = (field t).value from rfl, delivered.2.2]
      simp [request, emit, raw, empty, Word.bits]
  next coded =>
    obtain ⟨_, limit, a, here, validTable, assigned, present⟩ := detail
    have has : ∃ w, (number .jpeg a.table).lookup t.meaning.symbol = some w := by
      let b : Alphabet := { a with kind := .jpeg }
      exact (read_code (a := b) (f := .jpeg) rfl validTable present).imp fun _ h => h.1
    obtain ⟨code, found⟩ := has
    obtain ⟨small, _, width⟩ := bounds validTable found
    have room : code.size + (field t).size ≤ 30 := by simp [field]; omega
    have delivered := Sent.delivered code (field t) room small plain
    have entry : liftCode (prefixOf output t) t.meaning.plain = Sent.entry code (field t).size := by
      have isCode := stored_code validTable assigned (s := t.meaning.symbol) (w := code) found
      rw [prefixOf, ite_eq_right coded, isCode]
      simp only [stored, liftCode, Sent.entry, field,
        show (256 * code.value + code.size) / 256 = code.value by omega,
        show (256 * code.value + code.size) % 256 = code.size by omega]
    unfold word
    rw [entry]
    refine ⟨delivered.1, ?_, ?_⟩
    · change (Sent.sent _ (field t).value).size ≤ 30
      rw [Sent.joined code (field t) room]
      exact room
    · rw [show t.payload = (field t).value from rfl, delivered.2.2]
      simp [request, emit, coded, Array.getElem?_map, here, found]

/-- One arbitrary occurrence of a valid kind. The table and
    plain length in the slot are forced by the fields of the kind.
    This is the point before any merge of two Huffman tables. -/
theorem occurrence {scan n k table symbol plain payload : Nat} {count kind : Nat → Nat}
    {value : Nat → Meaning} {tables output}
    (listed : Kinds.enumerated scan n count kind value) (small : k < 512) (live : count k ≠ 0)
    (layout : Kinds.means scan k table symbol plain)
    (fits : ready tables output ⟨⟨table, symbol, plain⟩, payload⟩) :
    ∃ i, i < n ∧ kind i = k ∧ (∀ j, j < n → kind j = k → j = i) ∧
      value i = ⟨table, symbol, plain⟩ ∧
      emit .jpeg (tables.map fun a => number .jpeg a.table)
        (request ⟨⟨table, symbol, plain⟩, payload⟩) =
          some ((word output ⟨value i, payload⟩).bits .jpeg) := by
  obtain ⟨i, inside, same, meaning, unique⟩ := (Kinds.lookup listed k small).1 live
  have correct := (layout _).mp meaning
  refine ⟨i, inside, same, unique, correct, ?_⟩
  rw [correct]
  exact (named fits).2.2

def stream (output : Nat → Nat → Nat) (items : List Item) :=
  (items.map (word output)).flatMap (·.bits .jpeg)

theorem emitted {tables output items} (ok : ∀ t ∈ (items : List Item), ready tables output t) :
    write .jpeg tables (items.map request) = some (stream output items) := by
  induction items with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first, tail⟩ := List.forall_mem_cons.mp ok
    exact write_cons (named first).2.2 (ih tail)

theorem appended {tables output items} (ok : ∀ t ∈ (items : List Item), ready tables output t)
    (b : Buffer) (clean : b.held.Clean) :
    (b.run .jpeg (items.map (word output))).bits .jpeg = b.bits .jpeg ++ stream output items := by
  apply Buffer.run_bits _ _ _ clean
  intro w member
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp member
  exact (named (ok t ht)).1

/-- If the outer parser supplies the same field lengths, the reader
    recovers the requested symbols and payloads at any bit offset. -/
theorem recovered {tables output items} (ok : ∀ t ∈ (items : List Item), ready tables output t)
    (validTables : tables.all fun a => a.kind.format = .jpeg && valid a.kind a.size a.table)
    (fits : (items.map request).all (·.fits tables))
    (file : File) (i : Nat) (feed : Feeds .jpeg file i (stream output items)) :
    read .jpeg tables file i ((items.map request).map Token.step) =
      .ok (items.map request, i + (stream output items).length) := by
  obtain ⟨bits, written, result⟩ := write_read validTables fits
  rw [emitted ok] at written
  cases written
  exact result file i feed

/-- info: 'Kotsubu.Spec.Jpeg.Issued.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.Issued.occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occurrence

/-- info: 'Kotsubu.Spec.Jpeg.Issued.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

/-- info: 'Kotsubu.Spec.Jpeg.Issued.appended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms appended

/-- info: 'Kotsubu.Spec.Jpeg.Issued.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

end Kotsubu.Spec.Jpeg.Issued
