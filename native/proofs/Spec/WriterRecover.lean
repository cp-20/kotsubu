import Spec.WriterRead

/-! # Recovery of the tokens and the exact final bit position -/

namespace Kotsubu.Spec.Writer

theorem number_names (f : Format) (table : Table) :
    (number f table).map Prod.fst = table.map Prod.fst := by
  unfold number
  split
  · rfl
  · have h := congrArg (List.map Prod.snd) (assign_labels (first table) table)
    simp only [List.map_map] at h ⊢
    exact h

private theorem number_lookup {f : Format} {table : Table} {s : Nat}
    (has : (table.lookup s).isSome) : ∃ w, (number f table).lookup s = some w := by
  obtain ⟨n, en⟩ := Option.isSome_iff_exists.mp has
  have mem : s ∈ (number f table).map Prod.fst := by
    rw [number_names]
    exact List.mem_map.mpr ⟨(s, n), mem_of_lookup en, rfl⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  apply Option.isSome_iff_exists.mp
  apply Option.isSome_iff_ne_none.mpr
  intro h
  have := List.lookup_eq_none_iff.mp h p hp
  simp at this

private theorem read_specified {a : Alphabet} {ps : Paths} {s bs file i}
    (v : valid a.kind a.size a.table) (got : specified a.kind.format a.size a.table = some ps)
    (mem : (s, bs) ∈ ps) (feed : Feeds a.kind.format file i bs) :
    a.read file i = .ok (s, i + bs.length) := by
  obtain ⟨k, size, table, more⟩ := a
  change valid k size table = true at v
  change specified k.format size table = some ps at got
  change Feeds k.format file i bs at feed
  cases f : k.format with
  | deflate =>
    obtain ⟨order, inside, room⟩ := valid_other v (by simp [f]) (by simp [f])
    rw [f, deflate_spec order, Option.some.injEq] at got
    rw [f] at feed
    subst ps
    obtain ⟨⟨n, x, sym⟩, h, eq⟩ := List.mem_map.mp mem
    cases eq
    simp only [Alphabet.read, f, deflate_rows order]
    exact (read_entry h (series_fits inside (Nat.le_of_eq room) _ h)).1 feed
  | webp =>
    rw [f] at got feed
    simp only [specified] at got
    cases e : Vp8l.codeOf (listed size table).toList with
    | error fault => simp [e, Except.toOption] at got
    | ok tree =>
      simp [e, Except.toOption] at got
      subst ps
      simp only [Alphabet.read, f, e, read_bind]
      exact tree_read mem feed
  | jpeg =>
    have := is_jpeg f
    subst k
    obtain ⟨inside, room, header⟩ := valid_jpeg v
    rw [f, jpeg_spec v, Option.some.injEq] at got
    subst ps
    obtain ⟨⟨n, x, sym⟩, h, eq⟩ := List.mem_map.mp mem
    cases eq
    simp only [Alphabet.read, f, header]
    exact (read_entry h (series_fits inside room _ h)).2 feed

theorem read_code {a : Alphabet} {f s} (format : a.kind.format = f)
    (v : valid a.kind a.size a.table) (has : (a.table.lookup s).isSome) :
    ∃ w, (number f a.table).lookup s = some w ∧
      ∀ file i, Feeds f file i (w.bits f) → a.read file i = .ok (s, i + (w.bits f).length) := by
  subst f
  obtain ⟨w, assigned⟩ := number_lookup (f := a.kind.format) has
  refine ⟨w, assigned, ?_⟩
  intro file i feed
  have ok := canonical _ _ _ v
  simp only [agrees, Bool.and_eq_true, Option.any_eq_true, List.isPerm_iff] at ok
  obtain ⟨ps, got, perm⟩ := ok.2
  apply read_specified v got _ feed
  exact perm.mem_iff.mpr (List.mem_map.mpr ⟨(s, w), mem_of_lookup assigned, rfl⟩)

theorem write_cons {f tables tokens t bits rest}
    (one : emit f ((tables : Array Alphabet).map fun a => number f a.table) t = some bits)
    (tail : write f tables tokens = some rest) :
    write f tables (t :: tokens) = some (bits ++ rest) := by
  unfold write at tail ⊢
  simp only [List.mapM_cons, one, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases h : tokens.mapM (emit f (tables.map fun a => number f a.table)) <;> simp [h] at tail ⊢
  exact tail

/-- Validity is needed only at the table selected by a coded
    token. A plain field needs no table at all. -/
def Token.suitable (f : Format) (tables : Array Alphabet) (t : Token) : Prop :=
  ∀ k s, t.code = some (k, s) → ∀ a, tables[k]? = some a →
    a.kind.format = f ∧ valid a.kind a.size a.table

theorem write_read_used {f : Format} {tables : Array Alphabet} {ts : List Token}
    (used : ∀ t ∈ ts, Token.suitable f tables t)
    (fits : ts.all (·.fits tables)) :
    ∃ bits, write f tables ts = some bits ∧
      ∀ file i, Feeds f file i bits →
        read f tables file i (ts.map Token.step) = .ok (ts, i + bits.length) := by
  induction ts with
  | nil => exact ⟨[], rfl, fun _ _ _ => rfl⟩
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at fits
    obtain ⟨validHead, validTail⟩ := List.forall_mem_cons.mp used
    obtain ⟨tail, written, decode⟩ := ih validTail fits.2
    obtain ⟨code, extra⟩ := t
    have fit := fits.1
    simp only [Token.fits, Bool.and_eq_true, decide_eq_true_eq] at fit
    cases code with
    | none =>
      refine ⟨extra.bits f ++ tail, write_cons (by rfl) written, ?_⟩
      intro file i feed
      obtain ⟨word, more⟩ := feed.append
      rw [bits_length] at more
      have val := read_word fit.1 word
      simp only [List.map_cons, Token.step, read, read_pure, read_bind, decode _ _ more,
        List.length_append, bits_length, Nat.add_assoc]
      split <;> rename_i h <;> simp only [h, ite_true, ite_false] at val <;> rw [val, read_bind]
    | some code =>
      obtain ⟨k, s⟩ := code
      obtain ⟨a, here, present⟩ := (Option.any_eq_true ..).mp fit.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at present
      have validA := validHead k s rfl a here
      obtain ⟨w, assigned, readW⟩ := read_code validA.1 validA.2 present.1
      refine ⟨(w.bits f ++ extra.bits f) ++ tail, write_cons ?_ written, ?_⟩
      · simp [emit, Array.getElem?_map, here, assigned]
      · intro file i feed
        obtain ⟨first, more⟩ := feed.append
        obtain ⟨word, extraBits⟩ := first.append
        rw [List.length_append, bits_length f extra, ← Nat.add_assoc] at more
        have val := read_word fit.1 extraBits
        simp only [List.map_cons, Token.step, read, here, read_pure, read_bind, readW _ _ word,
          present.2, decode _ _ more]
        split <;> rename_i h <;> simp only [h, ite_true, ite_false] at val ⊢ <;>
          rw [val, read_bind] <;> simp [Nat.add_assoc]

/-- The decoding result depends only on the bits in this interval.
    The first token can start anywhere in a byte. -/
theorem write_read {f : Format} {tables : Array Alphabet} {ts : List Token}
    (validTables : tables.all fun a => a.kind.format = f && valid a.kind a.size a.table)
    (fits : ts.all (·.fits tables)) :
    ∃ bits, write f tables ts = some bits ∧
      ∀ file i, Feeds f file i bits →
        read f tables file i (ts.map Token.step) = .ok (ts, i + bits.length) := by
  apply write_read_used _ fits
  intro t ht k s code a here
  have ok := Array.all_eq_true_iff_forall_mem.mp validTables a (Array.mem_of_getElem? here)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using ok

theorem tokens : Tokens := by
  intro f tables ts front back validTables fits
  obtain ⟨bits, written, correct⟩ := write_read validTables fits
  apply (Option.any_eq_true ..).mpr
  refine ⟨bits, written, ?_⟩
  have feed := (packed_feeds f (front ++ bits ++ back)).append.1.append.2
  rw [Nat.zero_add] at feed
  simp only [recovers, unpack_pack, Except.bind, correct _ _ feed]
  simp [Except.toOption]

/-- info: 'Kotsubu.Spec.Writer.write_read_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms write_read_used

end Kotsubu.Spec.Writer
