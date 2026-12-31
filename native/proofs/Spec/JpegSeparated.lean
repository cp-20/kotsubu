import Spec.JpegFields

/-! # What the reader knows at a JPEG symbol

The length of the first field follows from the mode, the table
and the symbol. Correction bits belong to a separate plain step,
whose length comes from the coefficients. Verify the split on the
actual emitted word, including its first and last bit. -/

namespace Kotsubu.Spec.Jpeg.Separated
open Writer Issued

def withLengths (mode k : Nat) (a : Alphabet) : Alphabet :=
  { a with more := Fields.more mode k }

def books (mode : Nat) (tables : Array Alphabet) :=
  tables.mapIdx (withLengths mode)

theorem table {tables : Array Alphabet} {k a} (mode : Nat) (here : tables[k]? = some a) :
    (books mode tables)[k]? = some (withLengths mode k a) := by
  obtain ⟨inside, same⟩ := Array.getElem?_eq_some_iff.mp here
  rw [books, Array.getElem?_eq_getElem (by simpa using inside), Array.getElem_mapIdx, same]

def width (mode : Nat) (t : Item) := Fields.initial mode t.meaning

def first (mode : Nat) (t : Item) : Token :=
  { request t with extra := (field t).part .jpeg 0 (width mode t) }

def rest (mode : Nat) (t : Item) : Word :=
  (field t).part .jpeg (width mode t) (t.meaning.plain - width mode t)

theorem clean (mode : Nat) (t : Item) : (first mode t).extra.Clean ∧ (rest mode t).Clean :=
  ⟨Word.part_clean _ _ _ _, Word.part_clean _ _ _ _⟩

theorem bits {mode t} (short : width mode t ≤ t.meaning.plain) :
    (first mode t).extra.bits .jpeg ++ (rest mode t).bits .jpeg = (field t).bits .jpeg := by
  have both := Word.parts .jpeg (field t) (n := width mode t)
    (m := t.meaning.plain - width mode t) (Nat.add_sub_of_le short)
  unfold first rest
  dsimp only
  rw [both]

theorem rejoined {mode t} (short : width mode t ≤ t.meaning.plain) (small : (field t).Clean) :
    (first mode t).extra.join .jpeg (rest mode t) = field t := by
  let both := (first mode t).extra.join .jpeg (rest mode t)
  obtain ⟨one, two⟩ := clean mode t
  have exactBits : both.bits .jpeg = (field t).bits .jpeg :=
    (Word.join_bits .jpeg one two).trans (bits short)
  have value : both.value = (field t).value := by
    have same := congrArg (fun l : List Bool => l.foldl Writer.extend 0) exactBits
    change (high both.size both.value).foldl Writer.extend 0 =
      (high (field t).size (field t).value).foldl Writer.extend 0 at same
    rwa [high_value (Word.join_clean .jpeg one two), high_value small] at same
  have size : both.size = (field t).size := Nat.add_sub_of_le short
  change both = field t
  rw [← show Word.mk both.size both.value = both from rfl, size, value]

/-- Tables for unrelated scans have no influence. -/
def formatted (tables : Array Alphabet) (t : Item) :=
  t.meaning.code < 4 → ∃ a, tables[t.meaning.code]? = some a ∧ a.kind = .jpeg

theorem selected {tables output t} (mode : Nat) (ok : ready tables output t)
    (format : formatted tables t) :
    (first mode t).suitable .jpeg (books mode tables) ∧ (first mode t).fits (books mode tables) := by
  have small := (clean mode t).1
  obtain ⟨_, detail⟩ := ok
  split at detail
  next raw =>
    refine ⟨?_, ?_⟩
    · intro k s h
      simp [first, request, raw] at h
    · simp [Token.fits, show (first mode t).code = none by simp [first, request, raw],
        show (first mode t).extra.value < 2 ^ (first mode t).extra.size from small]
  next coded =>
    obtain ⟨index, _, a, here, v, _, present⟩ := detail
    obtain ⟨b, slot, kind⟩ := format index
    rw [here, Option.some.injEq] at slot
    subst b
    have code : (first mode t).code = some (t.meaning.code, t.meaning.symbol) := by
      simp [first, request, coded]
    refine ⟨?_, ?_⟩
    · intro k s h entry atSlot
      rw [code, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [table mode here, Option.some.injEq] at atSlot
      subst entry
      simp [withLengths, kind, Kind.format, v]
    · have plain : (first mode t).extra.size = Fields.more mode t.meaning.code t.meaning.symbol := by
        change Fields.initial mode t.meaning = _
        rw [Fields.initial, ite_eq_right coded]
      simp only [Token.fits, Bool.and_eq_true, decide_eq_true_eq, code]
      exact ⟨small, (Option.any_eq_true ..).mpr ⟨_, table mode here,
        (Bool.and_eq_true ..).mpr ⟨present, decide_eq_true plain.symm⟩⟩⟩

theorem emitted {tables output t mode} (ok : ready tables output t)
    (short : width mode t ≤ t.meaning.plain) :
    ∃ start, Writer.emit .jpeg ((books mode tables).map fun a => number .jpeg a.table)
        (first mode t) = some start ∧
      start ++ (rest mode t).bits .jpeg = (word output t).bits .jpeg := by
  have sent := (named ok).2.2
  have cut := bits short
  obtain ⟨_, detail⟩ := ok
  split at detail
  next raw =>
    refine ⟨(first mode t).extra.bits .jpeg, ?_, ?_⟩
    · simp [Writer.emit, first, request, raw]
    · simp [Writer.emit, request, raw] at sent
      exact cut.trans sent
  next coded =>
    obtain ⟨_, _, a, here, v, _, present⟩ := detail
    let b : Alphabet := { a with kind := .jpeg }
    obtain ⟨w, found, _⟩ := read_code (a := b) (f := .jpeg) rfl v present
    change (number .jpeg a.table).lookup t.meaning.symbol = some w at found
    refine ⟨w.bits .jpeg ++ (first mode t).extra.bits .jpeg, ?_, ?_⟩
    · simp [Writer.emit, first, request, coded, Array.getElem?_map, table mode here,
        withLengths, found]
    · simp [Writer.emit, request, coded, Array.getElem?_map, here, found] at sent
      rw [List.append_assoc, cut, sent]
/-- info: 'Kotsubu.Spec.Jpeg.Separated.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table

/-- info: 'Kotsubu.Spec.Jpeg.Separated.clean' does not depend on any axioms -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.Separated.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.Separated.rejoined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rejoined

/-- info: 'Kotsubu.Spec.Jpeg.Separated.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

/-- info: 'Kotsubu.Spec.Jpeg.Separated.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

end Kotsubu.Spec.Jpeg.Separated
