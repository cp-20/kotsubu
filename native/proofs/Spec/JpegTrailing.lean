import Spec.JpegSparse

/-! # Finishing the first AC scan of a block

Only a band with positions left over needs an end marker. For
a sequential block it covers just that block. In a progressive
scan it can cover several. In both cases we count its bits, and
the marker itself contributes no coefficient. -/

namespace Kotsubu.Spec.Jpeg.Trailing
open Writer Coefficient BandStep BandProgram Sparse

def closes (mode blocks : Nat) :=
  mode = 3 ∧ blocks = 1 ∨ mode = 1 ∧ 0 < blocks ∧ blocks ≤ 32767

def marker (mode blocks : Nat) : Op :=
  if mode = 3 then .stop else .run blocks

def program (mode blocks last k : Nat) (xs : Levels) :=
  code k xs ++ if endAt k xs ≤ last then [marker mode blocks] else []

theorem finalStep {s : HeaderNames.Scan} {scan : Scan} {side blocks : Nat} {c : Cursor}
    (kind : closes s.mode blocks) (space : c.k ≤ scan.last) (live : c.ends = 0) :
    let op := marker s.mode blocks
    let next := advance s scan side c op
    Valid s scan side c [op] ∧ next.k = c.k ∧ next.levels = c.levels ∧ next.ends = blocks := by
  rcases kind with ⟨seq, rfl⟩ | ⟨prog, pos, size⟩
  · simp only [marker, seq, ite_true]
    exact ⟨.cons space live seq (.nil (.inr (Nat.zero_lt_succ 0))), rfl, rfl, rfl⟩
  · have which : marker s.mode blocks = .run blocks := by simp [marker, prog]
    simp only [which]
    exact ⟨.cons space live ⟨prog, pos, size⟩ (.nil (.inr pos)), rfl, rfl, rfl⟩

theorem complete {s : HeaderNames.Scan} {scan : Scan} {side blocks : Nat} {c : Cursor} {xs}
    (kind : closes s.mode blocks) (live : c.ends = 0) (ok : allows scan c.k xs) :
    let ops := program s.mode blocks scan.last c.k xs
    let out := play s scan side c ops
    Valid s scan side c ops ∧ out.k = endAt c.k xs ∧ out.levels = write scan c.levels xs ∧
      out.ends = if endAt c.k xs ≤ scan.last then blocks else 0 := by
  obtain ⟨k, levels, active, before⟩ := written s scan side c xs live ok
  dsimp only [program]
  by_cases room : endAt c.k xs ≤ scan.last
  · rw [ite_eq_left room, ite_eq_left room, join]
    obtain ⟨done, kk, a, n⟩ := finalStep kind (scan := scan) (by omega) active (side := side)
    exact ⟨before _ done, kk.trans k, a.trans levels, n⟩
  · rw [ite_eq_right room, ite_eq_right room]
    refine ⟨before [] (.nil (.inl (by omega))), ?_⟩
    rw [List.append_nil]
    exact ⟨k, levels, active⟩

def tokens (mode side blocks last k : Nat) (xs : Levels) :=
  inputs mode side (program mode blocks last k xs)

theorem encoded {s : HeaderNames.Scan} {scan : Scan} {side blocks : Nat} {c : Cursor} {xs}
    (which : modeOK scan s.mode side) (kind : closes s.mode blocks)
    (live : c.ends = 0) (ok : allows scan c.k xs) :
    Events.fits s.mode (tokens s.mode side blocks scan.last c.k xs) :=
  BandProgram.fits which (complete (side := side) kind live ok).1

theorem read {s : HeaderNames.Scan} {scan : Scan} {side blocks : Nat} {c : Cursor} {xs file}
    (which : modeOK scan s.mode side) (kind : closes s.mode blocks)
    (live : c.ends = 0) (ok : allows scan c.k xs) (bound : scan.last < 64)
    (known : ready s (tokens s.mode side blocks scan.last c.k xs))
    (feed : Feeds .jpeg file c.bit (s.stream (tokens s.mode side blocks scan.last c.k xs))) :
    scan.codes (scan.firstAc (book s (2 + side)) file) 64 c =
      .ok { bit := c.bit + (s.stream (tokens s.mode side blocks scan.last c.k xs)).length
            k := endAt c.k xs, levels := write scan c.levels xs
            ends := if endAt c.k xs ≤ scan.last then blocks else 0 } := by
  obtain ⟨valid, k, a, n⟩ := complete (side := side) kind live ok
  rw [BandProgram.block which bound valid known feed]
  have b := bits s scan side c (program s.mode blocks scan.last c.k xs)
  unfold tokens
  rw [← n, ← b, ← k, ← a]

/-- info: 'Kotsubu.Spec.Jpeg.Trailing.finalStep' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms finalStep

/-- info: 'Kotsubu.Spec.Jpeg.Trailing.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

/-- info: 'Kotsubu.Spec.Jpeg.Trailing.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.Trailing.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.Trailing
