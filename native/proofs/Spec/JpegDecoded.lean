import Spec.JpegSeparated

/-! # Recovering JPEG fields from the packed scan

First decode the symbol and its immediate field. If earlier
coefficients need correction, the outer scan supplies the number
of trailing bits. This can vary between occurrences of the same
symbol in a single table. The table need only be present when the
particular scan uses it. -/

namespace Kotsubu.Spec.Jpeg.Decoded
open Writer HeaderNames

def plain (w : Word) : List Token :=
  if w.size = 0 then [] else [⟨none, w⟩]

def pieces (mode : Nat) (t : Issued.Item) :=
  Separated.first mode t :: plain (Separated.rest mode t)

def tokens (s : Scan) (items : List Input) :=
  items.flatMap fun t => pieces s.mode (s.item t)

theorem one_plain {tables : Array Alphabet} {w : Word} (clean : w.Clean) :
    ∀ t ∈ plain w, t.suitable .jpeg tables ∧ t.fits tables := by
  unfold plain
  split
  · simp
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    simp [Token.suitable, Token.fits, show w.value < 2 ^ w.size from clean]

theorem write_plain {tables ts bits} (w : Word) (tail : write .jpeg tables ts = some bits) :
    write .jpeg tables (plain w ++ ts) = some (w.bits .jpeg ++ bits) := by
  unfold plain
  split
  next empty => simpa [Word.bits, empty] using tail
  next => exact write_cons (by rfl) tail

theorem appended {tables output t mode tokens tail} (ready : Issued.ready tables output t)
    (short : Separated.width mode t ≤ t.meaning.plain)
    (written : write .jpeg (Separated.books mode tables) tokens = some tail) :
    write .jpeg (Separated.books mode tables) (pieces mode t ++ tokens) =
      some ((Issued.word output t).bits .jpeg ++ tail) := by
  obtain ⟨start, first, same⟩ := Separated.emitted ready short
  rw [← same, List.append_assoc]
  exact write_cons first (write_plain _ written)

/-- The observations used in a scan, including a kind from the
    ten cases in Fields.Shape for each input word. -/
structure Account (s : Scan) (items : List Input) : Prop where
  counted : Weights.Counted (items.map Input.kind) s.count
  room : items.length < 2 ^ 32
  slots : Kinds.enumerated s.mode s.n s.count s.kind s.value
  tables : Construction.passes s
  input : ∀ t ∈ items, t.payload < 2 ^ t.meaning.plain ∧ ∃ n, Fields.Shape s.mode t.kind t.meaning n

structure Prepared (s : Scan) (t : Input) : Prop where
  ready : Issued.ready s.tables s.output (s.item t)
  formatted : Separated.formatted s.tables (s.item t)
  short : Separated.width s.mode (s.item t) ≤ (s.item t).meaning.plain
  equal : s.packed t = Issued.word s.output (s.item t)

theorem checked {s items} (record : Account s items) : ∀ t ∈ items, Prepared s t := by
  have shape (t : Input) (ht : t ∈ items) :
      Construction.layout s t ∧ Separated.width s.mode (s.item t) ≤ (s.item t).meaning.plain := by
    obtain ⟨small, n, kind⟩ := record.input t ht
    obtain ⟨layout, sum⟩ := Fields.described kind small
    exact ⟨layout, Nat.le.intro sum⟩
  obtain ⟨ok, format⟩ := Construction.checked record.counted record.room record.slots record.tables
    (fun t ht => (shape t ht).1)
  intro t ht
  have out := HeaderNames.stored ok ht
  exact ⟨out.1, format t ht, (shape t ht).2, out.2⟩

theorem written {s : Scan} {items : List Input} (all : ∀ t ∈ items, Prepared s t) :
    write .jpeg (Separated.books s.mode s.tables) (tokens s items) = some (s.stream items) := by
  induction items with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp all
    rw [show s.stream (t :: ts) = (s.packed t).bits .jpeg ++ s.stream ts from rfl, one.equal]
    exact appended one.ready one.short (ih more)

theorem usable {s : Scan} {items : List Input} (all : ∀ t ∈ items, Prepared s t) :
    ∀ t ∈ tokens s items, t.suitable .jpeg (Separated.books s.mode s.tables) ∧
      t.fits (Separated.books s.mode s.tables) := by
  intro u member
  obtain ⟨t, ht, inside⟩ := List.mem_flatMap.mp member
  obtain ⟨ready, format, _, _⟩ := all t ht
  rcases List.mem_cons.mp inside with rfl | trailing
  · exact Separated.selected _ ready format
  · exact one_plain (Separated.clean s.mode (s.item t)).2 _ trailing

theorem recovered {s items} (record : Account s items)
    (file : File) (start : Nat) (feed : Feeds .jpeg file start (s.stream items)) :
    read .jpeg (Separated.books s.mode s.tables) file start ((tokens s items).map Token.step) =
      .ok (tokens s items, start + (s.stream items).length) := by
  have prepared := checked record
  have every := usable prepared
  obtain ⟨bits, emit, decode⟩ := write_read_used (fun t ht => (every t ht).1)
    (List.all_eq_true.mpr fun t ht => (every t ht).2)
  rw [written prepared] at emit
  cases emit
  exact decode _ _ feed
/-- info: 'Kotsubu.Spec.Jpeg.Decoded.one_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_plain

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.write_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_plain

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.appended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms appended

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.usable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms usable

/-- info: 'Kotsubu.Spec.Jpeg.Decoded.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

end Kotsubu.Spec.Jpeg.Decoded
