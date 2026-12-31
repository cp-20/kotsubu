import Spec.JpegCoefficient

/-! # JPEG zero runs and end markers through the DHT

The two readers agree on end-of-band runs. In the sequential
case a run of one has no following bits. The distinct symbol for
sixteen zero coefficients advances the first scan by sixteen
places and preserves the whole array. -/

namespace Kotsubu.Spec.Jpeg.EndCodes
open Writer Coefficient Events

def skip (mode side : Nat) :=
  Fragments.put (Passes.shift mode) (Kinds.token side 15 0) (2 + side) 240 ⟨0, 0⟩

def stop (side : Nat) :=
  Fragments.put 7 (Kinds.token side 0 0) (2 + side) 0 ⟨0, 0⟩

theorem skip_fits {mode side : Nat}
    (which : (mode = 1 ∨ mode = 2) ∧ side = 0 ∨ mode = 3 ∧ side < 2) :
    fits mode (skip mode side) := by
  unfold skip
  have high {x : Nat} (h : x = 15) : Fields.Shape mode (Kinds.token side x 0) ⟨2 + side, 240, 0⟩ 0 := by
    rw [h]
    exact .zeros (by omega) (by omega)
  refine parts (by unfold Word.Clean; decide) (high ?_) ?_ (by simp)
  · decide
  · intro m
    have : side = 0 := by omega
    simp [this, Kinds.token]

theorem stop_fits {side : Nat} (component : side < 2) : fits 3 (stop side) := by
  unfold stop
  exact parts (by unfold Word.Clean; decide) (.stop component) (by omega) (by simp)

theorem firstSkip {s : HeaderNames.Scan} {side : Nat} {file}
    (scan : Scan) (c : Cursor) (ok : ready s (skip s.mode side)) (component : side < 2)
    (valid : c.k + 16 ≤ scan.last) (feed : Feeds .jpeg file c.bit (s.stream (skip s.mode side))) :
    scan.firstAc (book s (2 + side)) file c =
      .ok { c with bit := c.bit + (s.stream (skip s.mode side)).length, k := c.k + 16 } := by
  unfold skip at ok feed ⊢
  obtain ⟨j, got, _, stop⟩ := get ok (by omega) (by unfold Word.Clean; decide) feed
  simp only [Nat.add_zero] at stop
  simp [Scan.firstAc, got, read_bind, rule, valid, read_pure, stop]

theorem firstStop {s : HeaderNames.Scan} {side : Nat} {file}
    (scan : Scan) (c : Cursor) (ok : ready s (stop side)) (component : side < 2)
    (feed : Feeds .jpeg file c.bit (s.stream (stop side))) :
    scan.firstAc (book s (2 + side)) file c =
      .ok { c with bit := c.bit + (s.stream (stop side)).length, ends := 1 } := by
  unfold stop at ok feed ⊢
  obtain ⟨j, got, _, last⟩ := get ok (by omega) (by unfold Word.Clean; decide) feed
  simp only [Nat.add_zero] at last
  simp [Scan.firstAc, got, read_bind, Scan.endOfBand, rule, highBits, read_pure, last]

theorem run {s : HeaderNames.Scan} {blocks : Nat} {file}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (positive : 0 < blocks) (bound : blocks ≤ 32767)
    (ok : ready s (Events.run s.mode blocks))
    (feed : Feeds .jpeg file c.bit (s.stream (Events.run s.mode blocks))) :
    let next := { c with bit := c.bit + (s.stream (Events.run s.mode blocks)).length, ends := blocks }
    scan.firstAc (book s 2) file c = .ok next ∧ scan.laterAc (book s 2) file c = .ok next := by
  unfold Events.run at ok feed ⊢
  obtain ⟨j, got, value, stop⟩ := get ok (by decide) (Ends.restored positive).1 feed
  obtain ⟨width, empty, _⟩ := Ends.name positive bound
  have small := (Ends.category (n := 15) positive).mpr (by omega)
  have full : Ends.symbol blocks / 16 = (Ends.payload blocks).size := width
  have few : (Ends.payload blocks).size < 15 := small
  simp only [Scan.firstAc, Scan.laterAc, got, read_bind, empty, full, few, true_and, ite_true,
    Scan.endOfBand, rule, progressive, Bool.true_or, value, stop, (Ends.restored positive).2, read_pure]

theorem refinement {blocks : Nat} (positive : 0 < blocks) (bound : blocks ≤ 32767) :
    (Events.run 2 blocks).map (TokenBuffer.value 2) =
      [((Ends.size blocks <<< 27) ||| (blocks - (1 <<< Ends.size blocks)))] := by
  have n := (Ends.category (n := 15) positive).mpr (by omega)
  have room : (Ends.payload blocks).size ≤ 16 := by change Ends.size blocks ≤ 16; omega
  have fits : (Ends.payload blocks).value < 2 ^ 23 :=
    Nat.lt_of_lt_of_le (Ends.restored positive).1 (Nat.pow_le_pow_right (by decide) (by omega))
  have low : blocks - (1 <<< Ends.size blocks) < 2 ^ 27 :=
    Nat.lt_trans fits (by decide : (2 : Nat) ^ 23 < 2 ^ 27)
  rw [← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  simp [Events.run, Fragments.put, Fragments.head, Fragments.whole room, Nat.not_lt_of_ge room,
    TokenBuffer.value, Ends.symbol, Passes.shift, Nat.shiftLeft_eq, Nat.mul_assoc]
  simp [Ends.payload, Nat.shiftLeft_eq]
/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.skip_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip_fits

/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.stop_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stop_fits

/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.firstSkip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstSkip

/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.firstStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstStop

/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.EndCodes.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refinement

end Kotsubu.Spec.Jpeg.EndCodes
