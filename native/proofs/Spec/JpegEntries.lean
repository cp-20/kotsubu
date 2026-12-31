import Spec.JpegDecoded

/-! # One entry per symbol and one meaning per used kind

The mask enumerates kinds. The header enumerates symbols. Several
kinds may share a symbol, so prove uniqueness in the two lists
separately. In both cases identify the word kept for this occurrence
and the value obtained by joining its decoded fields. -/

namespace Kotsubu.Spec.Jpeg.Entries
open HeaderNames Writer Decoded

theorem once {names : List Nat} {s} (unique : names.Nodup) (member : s ∈ names) :
    names.count s = 1 := by
  obtain ⟨left, right, eq⟩ := List.append_of_mem member
  have p : names.Perm (s :: (left ++ right)) := by rw [eq]; exact List.perm_middle
  have absent := (List.nodup_cons.mp (p.nodup unique)).1
  have zero : (left ++ right).count s = 0 := by
    apply Classical.byContradiction
    intro h
    exact absent ((Histogram.present (ds := left ++ right)
      (r := fun k => (left ++ right).count k) (fun _ => rfl) s).mpr h)
  rw [p.count_eq, List.count_cons, zero]
  simp

def names (s : Scan) (t : Input) :=
  ∃ i, i < s.n ∧ s.kind i = t.kind ∧ s.value i = t.meaning ∧
    (∀ j, j < s.n → s.kind j = t.kind → j = i)

def issued (s : Scan) (t : Issued.Item) :=
  if t.meaning.code = 4 then Issued.prefixOf s.output t = 0 else
    ∃ a w, s.tables[t.meaning.code]? = some a ∧ a.kind = .jpeg ∧
      (a.table.map Prod.fst).count t.meaning.symbol = 1 ∧
      ((number .jpeg a.table).map Prod.fst).count t.meaning.symbol = 1 ∧
      (t.meaning.symbol, w) ∈ number .jpeg a.table ∧
      (∀ v, (t.meaning.symbol, v) ∈ number .jpeg a.table → v = w) ∧
      1 ≤ w.size ∧ w.size ≤ 16 ∧ w.value < 2 ^ w.size ∧
      Issued.prefixOf s.output t = 256 * w.value + w.size

theorem unique_kind {s items t} (record : Account s items) (member : t ∈ items) :
    names s t := by
  obtain ⟨small, n, shape⟩ := record.input t member
  have bound := (Fields.room shape).1
  have len : (items.map Input.kind).length < 2 ^ 32 := by simpa using record.room
  have positive := (Tally.present (Weights.batches record.counted) len _ bound).2.mpr
    (List.mem_map.mpr ⟨t, member, rfl⟩)
  obtain ⟨i, inside, index, property, only⟩ := (Kinds.lookup record.slots _ bound).1 positive
  exact ⟨i, inside, index, (Fields.specified shape _).mp property, only⟩

theorem unique_symbol {s : Scan} {t : Issued.Item} (ok : Issued.ready s.tables s.output t)
    (format : Separated.formatted s.tables t) : issued s t := by
  obtain ⟨_, detail⟩ := ok
  unfold issued
  split at detail
  next raw => simp [raw, Issued.prefixOf]
  next coded =>
    rw [ite_eq_right coded]
    obtain ⟨inside, _, a, slot, v, kept, present⟩ := detail
    obtain ⟨b, here, jpeg⟩ := format inside
    rw [slot, Option.some.injEq] at here
    subst b
    have good : valid a.kind a.size a.table := jpeg.symm ▸ v
    have kind : a.kind.format = .jpeg := by simp [jpeg, Kind.format]
    obtain ⟨word, found, _⟩ := read_code kind good present
    have distinct : ((number .jpeg a.table).map Prod.fst).Nodup := by
      rw [number_names]
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
      exact v.1.2
    have inBook := mem_of_lookup found
    have count := once distinct (List.mem_map.mpr ⟨_, inBook, rfl⟩)
    have one := count
    rw [number_names] at one
    obtain ⟨clean, pos, width⟩ := Issued.bounds v found
    refine ⟨a, word, slot, jpeg, one, count, inBook, ?_, pos, width, clean, ?_⟩
    · intro w h
      exact Option.some.inj ((lookup_of_mem distinct h).symm.trans found)
    · rw [Issued.prefixOf, ite_eq_right coded]
      exact stored_code v kept found

theorem value {s items t} (record : Account s items) (member : t ∈ items) :
    names s t ∧ issued s (s.item t) ∧ s.packed t = Issued.word s.output (s.item t) ∧
      (Separated.first s.mode (s.item t)).extra.join .jpeg (Separated.rest s.mode (s.item t)) =
        ⟨t.meaning.plain, t.payload⟩ := by
  have item := checked record t member
  refine ⟨unique_kind record member, unique_symbol item.ready item.formatted, item.equal, ?_⟩
  rw [Separated.rejoined item.short item.ready.1]
  simp [Issued.field, Scan.item, (Sharing.fields s.dc s.ac t.meaning).2]
/-- info: 'Kotsubu.Spec.Jpeg.Entries.once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms once

/-- info: 'Kotsubu.Spec.Jpeg.Entries.unique_kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique_kind

/-- info: 'Kotsubu.Spec.Jpeg.Entries.unique_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique_symbol

/-- info: 'Kotsubu.Spec.Jpeg.Entries.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

end Kotsubu.Spec.Jpeg.Entries
