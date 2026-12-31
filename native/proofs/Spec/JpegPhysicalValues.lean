import Spec.JpegPhysicalCounts

/-! # From a counted integer to its full JPEG input

No Huffman construction is needed for this step. Even if
distinct kinds have the same symbol, a directory lookup must
recover its table number, the symbol, the number of plain bits
and every one of those bits. Every directory slot is reached
by at least one word at an actual index of the stream. -/

namespace Kotsubu.Spec.Jpeg.PhysicalValues
open HeaderNames PhysicalSlot PhysicalCounts

structure Indexed (s : HeaderNames.Scan) (raw : List Nat) (xs : List Input) : Prop where
  measured : Measured s raw
  fit : Events.fits s.mode xs
  same : raw = xs.map (TokenBuffer.value s.mode)

def points (s : HeaderNames.Scan) (x j : Nat) :=
  j < s.n ∧ s.kind j = high s.mode x

def unpack (s : HeaderNames.Scan) (x j : Nat) : Input :=
  ⟨high s.mode x, s.value j, low s.mode x⟩

variable {s : HeaderNames.Scan} {raw : List Nat} {xs : List Input}
  {t : Input} {i j x : Nat}

theorem named (p : Indexed s raw xs) (member : t ∈ xs) : Entries.names s t := by
  have written : TokenBuffer.value s.mode t ∈ raw := by rw [p.same]; exact List.mem_map_of_mem member
  obtain ⟨j, inside, kind, meaning, only⟩ := PhysicalCounts.unique p.measured p.fit p.same written
  rw [(parts p.fit member).1] at kind meaning only
  obtain ⟨n, shape⟩ := (p.fit t member).2.1
  exact ⟨j, inside, kind, (Fields.specified shape _).mp meaning, only⟩

theorem word (p : Indexed s raw xs) (here : xs[i]? = some t) :
    raw[i]? = some (TokenBuffer.value s.mode t) := by
  rw [p.same, List.getElem?_map, here, Option.map_some]

theorem fields (p : Indexed s raw xs) (atI : raw[i]? = some x) :
    ∃ t, xs[i]? = some t ∧ high s.mode x = t.kind ∧ low s.mode x = t.payload := by
  rw [p.same, List.getElem?_map] at atI
  cases here : xs[i]? with
  | none => simp [here] at atI
  | some t =>
    simp only [here, Option.map_some, Option.some.injEq] at atI
    subst x
    exact ⟨t, rfl, parts p.fit (List.mem_of_getElem? here)⟩

attribute [local irreducible] PhysicalSlot.high PhysicalSlot.low

theorem unique (p : Indexed s raw xs) (atI : raw[i]? = some x) :
    ∃ j, points s x j ∧ xs[i]? = some (unpack s x j) ∧ ∀ k, points s x k → k = j := by
  obtain ⟨t, here, tag, bits⟩ := fields p atI
  obtain ⟨j, inside, kind, meaning, only⟩ := named p (List.mem_of_getElem? here)
  refine ⟨j, ⟨inside, kind.trans tag.symm⟩, ?_, fun k f => only k f.1 (f.2.trans tag)⟩
  rw [unpack, tag, bits, meaning, here]

theorem exactInput (p : Indexed s raw xs) (atI : raw[i]? = some x) (hit : points s x j) :
    xs[i]? = some (unpack s x j) := by
  obtain ⟨k, _, here, only⟩ := unique p atI
  rwa [only j hit]

theorem every (p : Indexed s raw xs) (inside : j < s.n) :
    ∃ i x : Nat, raw[i]? = some x ∧ points s x j ∧ xs[i]? = some (unpack s x j) := by
  obtain ⟨x, member, tag⟩ := PhysicalCounts.used p.measured inside
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp member
  have hit : points s x j := ⟨inside, tag.symm⟩
  exact ⟨i, x, here, hit, exactInput p here hit⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.exactInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactInput

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalValues.every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every

end Kotsubu.Spec.Jpeg.PhysicalValues
