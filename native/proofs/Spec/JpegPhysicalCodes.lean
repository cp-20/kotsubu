import Spec.JpegPhysicalScans

/-! # The code and payload selected by every counted JPEG word

Read the actual integer at the chosen index. Its unique slot
recovers its table, symbol and payload length. After table
construction each coded symbol occurs once in its selected
book. A plain token uses no prefix. Rejoining the separated
fields preserves all of the original plain bits. -/

namespace Kotsubu.Spec.Jpeg.PhysicalCodes
open PhysicalValues PhysicalScans

structure Given (s : HeaderNames.Scan) (ws : List Nat) (xs : List HeaderNames.Input) : Prop where
  counts : PhysicalCounts.Measured s ws
  seen : Observed s ws xs
  built : Construction.passes s

def issued (s : HeaderNames.Scan) (x j : Nat) :=
  let t := unpack s x j
  Entries.issued s (s.item t) ∧ Passes.load s.bits s.mode x = Issued.word s.output (s.item t) ∧
    (Separated.first s.mode (s.item t)).extra.join .jpeg (Separated.rest s.mode (s.item t)) =
      ⟨t.meaning.plain, t.payload⟩

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List HeaderNames.Input}
  {i x j : Nat}

theorem accounted (h : Given s ws xs) : Decoded.Account s xs ∧ TokenBuffer.physical s.mode xs :=
  SquareBytes.accounted (tables h.counts h.seen h.built) (index h.counts h.seen).fit

attribute [local irreducible] Entries.issued HeaderNames.Scan.item Issued.word
  Separated.first Separated.rest unpack

theorem code (h : Given s ws xs) (here : ws[i]? = some x) (hit : points s x j) :
    xs[i]? = some (unpack s x j) ∧ issued s x j := by
  have p := index h.counts h.seen
  have input := PhysicalValues.exactInput p here hit
  obtain ⟨_, prefixCode, load, plain⟩ := Entries.value (accounted h).1 (List.mem_of_getElem? input)
  have eq := Option.some.inj ((word p input).symm.trans here)
  refine ⟨input, prefixCode, ?_, plain⟩
  change Passes.load s.bits s.mode (TokenBuffer.value s.mode (unpack s x j)) = _ at load
  rwa [eq] at load

attribute [local irreducible] issued points

theorem unique (h : Given s ws xs) (here : ws[i]? = some x) :
    ∃ j, points s x j ∧ xs[i]? = some (unpack s x j) ∧ issued s x j ∧
      ∀ k, points s x k → k = j := by
  obtain ⟨j, hit, input, only⟩ := PhysicalScans.unique h.counts h.seen here
  exact ⟨j, hit, input, (code h here hit).2, only⟩

theorem every (h : Given s ws xs) (inside : j < s.n) :
    ∃ i x : Nat, ws[i]? = some x ∧ points s x j ∧
      xs[i]? = some (unpack s x j) ∧ issued s x j := by
  obtain ⟨i, x, here, hit, _⟩ := needed h.counts h.seen inside
  exact ⟨i, x, here, hit, code h here hit⟩

theorem wordAt (h : Given s ws xs) (here : ws[i]? = some x) :
    PhysicalWords.atWord s xs i x := by
  obtain ⟨j, _, got, sent, _⟩ := unique h here
  have eq := Option.some.inj ((word (index h.counts h.seen) got).symm.trans here)
  unfold issued at sent
  exact ⟨_, got, eq, PhysicalValues.named (index h.counts h.seen) (List.mem_of_getElem? got), sent⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCodes.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accounted

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCodes.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms code

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCodes.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCodes.every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCodes.wordAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wordAt

end Kotsubu.Spec.Jpeg.PhysicalCodes
