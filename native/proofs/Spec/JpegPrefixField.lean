import Spec.JpegFragments

/-! # Read a prefix followed by the whole JPEG amplitude

Find the table the writer finally selected. Its DHT reads the
symbol at the original bit index. The extra bits that follow are
the complete field in file order, even when part of the field was
sent in a separate raw token. -/

namespace Kotsubu.Spec.Jpeg.PrefixField
open Writer HeaderNames Fragments

def selected (s : Scan) (table : Nat) : Nat :=
  if s.dc && table == 1 then 0 else if s.ac && table == 3 then 2 else table

theorem chosen (s : Scan) (t : Input) :
    (s.item t).meaning.code = selected s t.meaning.code := by
  unfold Scan.item Sharing.chosen selected
  split
  · rfl
  · split <;> rfl

theorem small (s : Scan) {table : Nat} (h : table < 4) : selected s table < 4 := by
  unfold selected
  split
  · decide
  · split <;> omega

def decodes (a : Alphabet) (symbol : Nat) (pre : List Bool) :=
  ∀ file i, Feeds .jpeg file i pre →
    (dht a.table).decode file i = .ok (symbol, i + pre.length)

theorem coded {s : Scan} {t : Input} (ready : Decoded.Prepared s t)
    (table : t.meaning.code < 4) :
    ∃ a pre, s.tables[selected s t.meaning.code]? = some a ∧ a.kind = .jpeg ∧
      decodes a t.meaning.symbol pre ∧
      (s.packed t).bits .jpeg = pre ++ (Word.mk t.meaning.plain t.payload).bits .jpeg := by
  have inside : (s.item t).meaning.code < 4 := by rw [chosen]; exact small s table
  have notRaw := Nat.ne_of_lt inside
  have detail := ready.ready.2
  rw [ite_eq_right notRaw] at detail
  obtain ⟨_, _, a, here, validTable, _, has⟩ := detail
  obtain ⟨b, pos, jpeg⟩ := ready.formatted inside
  rw [here, Option.some.injEq] at pos
  subst b
  have ok : valid a.kind a.size a.table := jpeg.symm ▸ validTable
  have format : a.kind.format = .jpeg := by simp [jpeg, Kind.format]
  obtain ⟨word, found, read⟩ := read_code format ok has
  have same : (s.item t).meaning.symbol = t.meaning.symbol := (Sharing.fields _ _ _).1
  refine ⟨a, word.bits .jpeg, ?_, jpeg, ?_, ?_⟩
  · rw [← chosen, here]
  · intro file i feed
    simpa only [Alphabet.read, format, same] using read file i feed
  · have emitted := (Issued.named ready.ready).2.2
    have part : Issued.field (s.item t) = ⟨t.meaning.plain, t.payload⟩ := field s t
    simp [Issued.request, emit, notRaw, Array.getElem?_map, here, found, part] at emitted
    rw [ready.equal, ← emitted]

theorem uncoded {s : Scan} {w : Word} (ready : Decoded.Prepared s (raw w)) :
    (s.packed (raw w)).bits .jpeg = w.bits .jpeg := by
  have emitted := (Issued.named ready.ready).2.2
  rw [plain] at emitted
  simp [emit] at emitted
  rw [ready.equal, ← emitted]

theorem split {s : Scan} {p kind table symbol : Nat} {w : Word}
    (inputs : ∀ t ∈ put p kind table symbol w, Decoded.Prepared s t) (code : table < 4)
    (clean : w.Clean) :
    ∃ a pre, s.tables[selected s table]? = some a ∧ a.kind = .jpeg ∧
      decodes a symbol pre ∧
      s.stream (put p kind table symbol w) = pre ++ w.bits .jpeg := by
  unfold put at inputs ⊢
  obtain ⟨headOK, rest⟩ := List.forall_mem_cons.mp inputs
  obtain ⟨a, pre, here, jpeg, read, bits⟩ := coded headOK code
  change (s.packed (head p kind table symbol w)).bits .jpeg = pre ++ (first p w).bits .jpeg at bits
  refine ⟨a, pre, here, jpeg, read, ?_⟩
  simp only [Scan.stream, List.map_cons, List.flatMap_cons, bits]
  by_cases h : p < w.size
  · rw [ite_eq_left h] at rest ⊢
    have tail := uncoded (rest _ List.mem_cons_self)
    obtain ⟨one, two⟩ := Fragments.clean p clean
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, tail, List.append_nil,
      List.append_assoc, ← Word.join_bits .jpeg one two, joined]
  · simp [h, whole (Nat.le_of_not_gt h)]

theorem read {s : Scan} {p kind table symbol : Nat} {w : Word}
    (inputs : ∀ t ∈ put p kind table symbol w, Decoded.Prepared s t) (code : table < 4)
    (clean : w.Clean) (file : File) (i : Nat)
    (feed : Feeds .jpeg file i (s.stream (put p kind table symbol w))) :
    ∃ a j, s.tables[selected s table]? = some a ∧ a.kind = .jpeg ∧
      (dht a.table).decode file i = .ok (symbol, j) ∧
      highBits file j w.size = .ok w.value ∧
      j + w.size = i + (s.stream (put p kind table symbol w)).length := by
  obtain ⟨a, pre, here, jpeg, symbolRead, bits⟩ := split inputs code clean
  rw [bits] at feed ⊢
  obtain ⟨start, stop⟩ := feed.append
  refine ⟨a, i + pre.length, here, jpeg, symbolRead file i start, read_word clean stop, ?_⟩
  simp [Nat.add_assoc]
/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.chosen' does not depend on any axioms -/
#guard_msgs in #print axioms chosen

/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small

/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.coded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coded

/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.uncoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uncoded

/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.PrefixField.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.PrefixField
