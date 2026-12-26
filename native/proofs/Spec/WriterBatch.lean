import Spec.WriterFinish

/-! # Several puts between two spills

A group can be one scalar append, the words of a WebP run or the literals
batched in a DEFLATE call. An observation records the original put arguments
including their high bits. Equating only their low bits would let a put
pollute the next one. -/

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

/-- Match the integer arguments before a single bit has been shifted.
    Each batch is the work done between two spills. -/
def Calls (f : Format) (tables : Array Alphabet) (ts : List Token) (gs : List Batch) : Prop :=
  (tables.all fun a => a.kind.format = f && valid a.kind a.size a.table) ∧
  ts.all (·.fits tables) ∧ pieces f tables ts = some gs.flatten

theorem Calls.clean {f tables ts gs} (h : Calls f tables ts gs) :
    ∀ w ∈ gs.flatten, w.Clean := by
  obtain ⟨ws, found, clean, _⟩ := pieces_write h.1 h.2.1
  rw [h.2.2, Option.some.injEq] at found
  exact found.symm ▸ clean

/-- At an arbitrary call, both words in JOIN_LOW/JOIN_HIGH are clean,
    including what has accumulated since the previous spill. -/
theorem Calls.at_put {f tables ts} {earlier later : List Batch} {left right : Batch} {w : Word}
    (h : Calls f tables ts (earlier ++ (left ++ w :: right) :: later))
    {s : Buffer} (start : s.held.Clean ∧ s.held.size < 8) :
    (left.foldl (Buffer.put f) (s.groups f earlier)).held.Clean ∧ w.Clean := by
  have clean := h.clean
  rw [List.flatten_append, List.flatten_cons, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_cons] at clean
  exact ⟨(Buffer.puts_clean _ _ _ (Buffer.groups_clean _ _ _ start).1 clean.2.1.1).1, clean.2.1.2.1⟩

theorem Calls.finish {f tables ts gs} (h : Calls f tables ts gs)
    {s : Buffer} (start : s.held.Clean ∧ s.held.size < 8) :
    ∃ bs, write f tables ts = some bs ∧ (s.groups f gs).finish f = pack f (s.bits f ++ bs) := by
  obtain ⟨ws, found, clean, written⟩ := pieces_write h.1 h.2.1
  rw [h.2.2, Option.some.injEq] at found
  subst ws
  refine ⟨_, written, ?_⟩
  rw [Buffer.finish_pack _ _ (Buffer.groups_clean f s gs start), Buffer.groups_bits f s gs start clean]

/-- The low bits of these two calls are eight zeros. Their integer values
    would make the writer emit 02. No token list can justify that call. -/
theorem dirty_word {tables ts} :
    ¬ Calls .webp tables ts [[⟨1, 2⟩, ⟨7, 0⟩]] := by
  intro h
  have bad : Word.Clean ⟨1, 2⟩ := h.clean _ (by simp)
  exact (by decide : ¬ (2 : Nat) < 2 ^ 1) bad

end Kotsubu.Spec.Writer
