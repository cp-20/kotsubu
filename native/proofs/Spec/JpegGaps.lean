import Spec.JpegBandProgram

/-! # A nonzero level after any number of zero positions

The high part of the gap becomes a sequence of sixteen-zero
symbols. The low nibble goes into the level's symbol. These are
exactly the positions skipped by the scan reader, including a gap
which needs all three complete runs in one block. -/

namespace Kotsubu.Spec.Jpeg.Gaps
open Writer BandStep BandProgram

def coding (z : Nat) (v : Int) : List Op :=
  List.replicate (z / 16) .skip ++ [.level (z % 16) v]

def zeroToken (side : Nat) : HeaderNames.Input :=
  ⟨side * 256 + 240, ⟨2 + side, 240, 0⟩, 0⟩

theorem skipped (mode side n : Nat) :
    inputs mode side (List.replicate n .skip) = List.replicate n (zeroToken side) := by
  have one : stream mode side .skip = [zeroToken side] := by
    simp [stream, EndCodes.skip, Fragments.put, Fragments.head, Fragments.first, Kinds.token, zeroToken]
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold inputs at ih ⊢
    rw [List.replicate_succ, List.flatMap_cons, one, ih, List.replicate_succ]
    rfl

theorem tokens (mode side z : Nat) (v : Int) :
    inputs mode side (coding z v) = List.replicate (z / 16) (zeroToken side) ++
      Events.ac mode side (z % 16) v := by
  rw [coding, ← skipped mode side (z / 16)]
  simp [inputs, stream]

theorem count (mode side z : Nat) (v : Int) :
    (inputs mode side (coding z v)).length =
      z / 16 + 1 + (if (if mode = 1 then 8 else 7) < Signed.width v then 1 else 0) := by
  rw [tokens, List.length_append, List.length_replicate]
  simp only [Events.ac, Fragments.put, Events.amplitude, List.length_cons]
  by_cases m : mode = 1
  · by_cases long : 8 < Signed.width v <;> simp [m, long, Nat.add_assoc]
  · by_cases long : 7 < Signed.width v <;> simp [m, long, Nat.add_assoc]

def precedes (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (code : List Op) :=
  ∀ tail, Valid s scan side (play s scan side c code) tail →
    Valid s scan side c (code ++ tail)

theorem jumps (s : HeaderNames.Scan) (scan : Scan) (side n : Nat) (c : Cursor)
    (live : c.ends = 0) (space : c.k + 16 * n ≤ scan.last) :
    let code := List.replicate n Op.skip
    let after := play s scan side c code
    after.k = c.k + 16 * n ∧ after.levels = c.levels ∧ after.ends = 0 ∧
      precedes s scan side c code := by
  induction n generalizing c with
  | zero =>
    simp [play, live, precedes]
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ]
    let next := advance s scan side c .skip
    have whereNext : next.k = c.k + 16 := rfl
    obtain ⟨k, levels, running, more⟩ := ih next live (by omega)
    change (play s scan side next _).k = _ ∧ _
    rw [k, whereNext]
    refine ⟨by omega, levels, running, ?_⟩
    intro tail rest
    exact .cons (by omega) live (show allowed scan s.mode c.k .skip from
      (by change c.k + 16 ≤ scan.last; omega)) (more tail rest)

theorem level (s : HeaderNames.Scan) (scan : Scan) (side z : Nat) (v : Int) (c : Cursor)
    (live : c.ends = 0) (space : c.k + z ≤ scan.last)
    (nonzero : v ≠ 0) (bound : v.natAbs < 1024) (width : Signed.width v + scan.low ≤ scan.bits + 2) :
    let after := play s scan side c (coding z v)
    after.k = c.k + z + 1 ∧
    after.levels = c.levels.setIfInBounds (c.k + z) (v * 2 ^ scan.low) ∧ after.ends = 0 ∧
    precedes s scan side c (coding z v) := by
  let front := List.replicate (z / 16) Op.skip
  let next := play s scan side c front
  obtain ⟨k, levels, active, before⟩ := jumps s scan side (z / 16) c live (by omega)
  change next.k = _ at k
  change next.levels = _ at levels
  have place : next.k + z % 16 = c.k + z := by omega
  have same : play s scan side c (coding z v) =
      advance s scan side next (.level (z % 16) v) := by
    simp [coding, play, List.foldl_append, next, front]
  dsimp only
  rw [same]
  refine ⟨?_, ?_, active, ?_⟩
  · change next.k + z % 16 + 1 = _
    rw [place]
  · change next.levels.setIfInBounds (next.k + z % 16) _ = _
    rw [place, levels]
  · intro tail rest
    rw [same] at rest
    rw [coding, List.append_assoc]
    apply before
    change Valid s scan side next (.level (z % 16) v :: tail)
    exact .cons (by omega) active ⟨by omega, nonzero, bound, width, by omega⟩ rest
/-- info: 'Kotsubu.Spec.Jpeg.Gaps.skipped' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms skipped

/-- info: 'Kotsubu.Spec.Jpeg.Gaps.tokens' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms tokens

/-- info: 'Kotsubu.Spec.Jpeg.Gaps.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.Gaps.jumps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jumps

/-- info: 'Kotsubu.Spec.Jpeg.Gaps.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level

end Kotsubu.Spec.Jpeg.Gaps
