import Spec.WriterFinish

/-! # Several words between two spills

A writer often adds several words before it writes the complete bytes: the
codes and extra bits of a match, or several literals at once. The bits stay
those of one word after the other if each word is clean when `put` gets it,
and also what `put` adds it to. CBMC proves both for the C code, at each call
(`WORD_CHECK` in memory/clean.h, and the promise of `append_bits()` in
alpha-mask.c). -/

namespace Kotsubu.Spec.Writer

abbrev Batch := List Word

def Buffer.group (f : Format) (s : Buffer) (xs : Batch) : Buffer :=
  (xs.foldl (Buffer.put f) s).spill f

def Buffer.groups (f : Format) (s : Buffer) (gs : List Batch) : Buffer :=
  gs.foldl (Buffer.group f) s

theorem Buffer.puts_clean (f : Format) (s : Buffer) (xs : Batch)
    (start : s.held.Clean) (clean : ∀ w ∈ xs, w.Clean) :
    (xs.foldl (Buffer.put f) s).held.Clean ∧
    (xs.foldl (Buffer.put f) s).held.size = s.held.size + (xs.map Word.size).sum := by
  induction xs generalizing s with
  | nil => simp [start]
  | cons w xs ih =>
    rw [List.forall_mem_cons] at clean
    have next : (s.put f w).held.Clean := Word.join_clean f start clean.1
    obtain ⟨ok, size⟩ := ih _ next clean.2
    refine ⟨ok, ?_⟩
    rw [List.foldl_cons, size, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    rfl

theorem Buffer.puts_bits (f : Format) (s : Buffer) (xs : Batch)
    (start : s.held.Clean) (clean : ∀ w ∈ xs, w.Clean) :
    (xs.foldl (Buffer.put f) s).bits f = s.bits f ++ xs.flatMap (·.bits f) := by
  induction xs generalizing s with
  | nil => simp
  | cons w xs ih =>
    rw [List.forall_mem_cons] at clean
    have next : (s.put f w).held.Clean := Word.join_clean f start clean.1
    rw [List.foldl_cons, ih _ next clean.2]
    simp [bits, put, Word.join_bits f start clean.1, List.append_assoc]

theorem Buffer.groups_clean (f : Format) (s : Buffer) (gs : List Batch)
    (start : s.held.Clean ∧ s.held.size < 8) :
    (s.groups f gs).held.Clean ∧ (s.groups f gs).held.size < 8 := by
  unfold groups
  induction gs generalizing s with
  | nil => exact start
  | cons xs gs ih =>
    apply ih
    exact ⟨Word.part_clean .., Nat.mod_lt _ (by decide)⟩

/-- Wherever the spills are, the output has the bits of all words in turn. -/
theorem Buffer.groups_bits (f : Format) (s : Buffer) (gs : List Batch)
    (start : s.held.Clean ∧ s.held.size < 8) (clean : ∀ w ∈ gs.flatten, w.Clean) :
    (s.groups f gs).bits f = s.bits f ++ gs.flatten.flatMap (·.bits f) := by
  unfold groups
  induction gs generalizing s with
  | nil => simp
  | cons xs gs ih =>
    rw [List.flatten_cons, List.forall_mem_append] at clean
    have next : (s.group f xs).held.Clean ∧ (s.group f xs).held.size < 8 :=
      ⟨Word.part_clean .., Nat.mod_lt _ (by decide)⟩
    rw [List.foldl_cons, ih _ next clean.2, group, spill_bits, puts_bits _ _ _ start.1 clean.1,
      List.flatten_cons, List.flatMap_append, List.append_assoc]

/-! ## Joined codes

Deflate joins the codes of several literals before it adds them, and has a
table with the joined codes of two literals. The order doesn't matter. -/

theorem Word.join_assoc (f : Format) (x y z : Word) :
    (x.join f y).join f z = x.join f (y.join f z) := by
  simp only [join, Nat.add_assoc, Word.mk.injEq, true_and]
  split
  · rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc]
  · rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_assoc, Nat.add_comm y.size]

/-- To add a joined word is to add one after the other. -/
theorem Buffer.put_join (f : Format) (s : Buffer) (x y : Word) :
    s.put f (x.join f y) = (s.put f x).put f y := by
  simp [put, Word.join_assoc]

/-! ## The words of tokens -/

/-- These groups have the words of these tokens: each code, and the bits
    behind it. -/
def Calls (f : Format) (tables : Array Alphabet) (ts : List Token) (gs : List Batch) : Prop :=
  (tables.all fun a => a.kind.format = f && valid a.kind a.size a.table) ∧
  ts.all (·.fits tables) ∧ pieces f tables ts = some gs.flatten

theorem Calls.clean {f tables ts gs} (h : Calls f tables ts gs) :
    ∀ w ∈ gs.flatten, w.Clean := by
  obtain ⟨ws, found, clean, _⟩ := pieces_write h.1 h.2.1
  rw [h.2.2, Option.some.injEq] at found
  exact found.symm ▸ clean

/-- The file is the one of the definition, wherever the spills are. -/
theorem Calls.finish {f tables ts gs} (h : Calls f tables ts gs)
    {s : Buffer} (start : s.held.Clean ∧ s.held.size < 8) :
    ∃ bs, write f tables ts = some bs ∧ (s.groups f gs).finish f = pack f (s.bits f ++ bs) := by
  obtain ⟨ws, found, clean, written⟩ := pieces_write h.1 h.2.1
  rw [h.2.2, Option.some.injEq] at found
  subst ws
  refine ⟨_, written, ?_⟩
  rw [Buffer.finish_pack _ _ (Buffer.groups_clean f s gs start), Buffer.groups_bits f s gs start clean]

/-! ## A word that isn't clean

`put(2, 1)` and then `put(0, 7)` should write eight zeros. But the first word
has a bit above its length, which gets into the second one. No tokens give
such a word, and the proofs of the C code refuse it. -/

example : (({} : Buffer).group .webp [⟨1, 0⟩, ⟨7, 0⟩]).bytes = [0] := by decide
example : (({} : Buffer).group .webp [⟨1, 2⟩, ⟨7, 0⟩]).bytes = [2] := by decide

theorem dirty_word {tables ts} :
    ¬ Calls .webp tables ts [[⟨1, 2⟩, ⟨7, 0⟩]] := by
  intro h
  have bad : Word.Clean ⟨1, 2⟩ := h.clean _ (by simp)
  exact (by decide : ¬ (2 : Nat) < 2 ^ 1) bad

end Kotsubu.Spec.Writer
