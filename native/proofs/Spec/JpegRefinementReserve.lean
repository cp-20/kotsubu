import Spec.JpegRefinementClose

/-! # Reserving space for the next 32 JPEG squares

The run count may already be 32767 on entry. Close the old
run before a new chunk if and only if the counter cannot
accommodate a complete chunk. Exactly 32735 still fits. -/

namespace Kotsubu.Spec.Jpeg.RefinementReserve
open RefinementCarried

def close (n : Nat) := decide (32767 - 32 < n)

def emit (old : List ACMany.Block) := if close old.length then old else []

def keep (old : List ACMany.Block) := if close old.length then [] else old

def raw (n : Nat) := if close n then [ACRunUpdate.code 2 n] else []

variable {scan : Scan} {old : List ACMany.Block} {s : HeaderNames.Scan}
  {left right : List HeaderNames.Input}

theorem needed (n : Nat) : close n = true ↔ 32767 < n + 32 := by
  rw [close, decide_eq_true_eq]
  omega

theorem split (old : List ACMany.Block) : emit old ++ keep old = old := by
  unfold emit keep
  split <;> simp

theorem room (old : List ACMany.Block) : (keep old).length ≤ 32735 := by
  unfold keep
  split
  · decide
  · rename_i no
    rw [needed] at no
    omega

theorem both (held : carried scan old) :
    carried scan (emit old) ∧ carried scan (keep old) := by
  unfold emit keep
  split
  · exact ⟨held, initial scan⟩
  · exact ⟨initial scan, held⟩

theorem words (old : List ACMany.Block) :
    raw old.length = RefinementClose.raw (emit old).length := by
  unfold raw emit
  split
  · rename_i full
    rw [needed] at full
    rw [RefinementClose.raw, ite_eq_right (by omega)]
  · rfl

theorem length (old : List ACMany.Block) : (emit old).length ≤ old.length := by
  unfold emit
  split <;> simp

attribute [local irreducible] ACFinish.file ACManyBytes.received ACMany.updated

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (held : carried scan old)
    (max : old.length ≤ 32767)
    (header : SquareBytes.Tables s (left ++ RefinementClose.words s.mode (emit old) ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let ws := RefinementClose.words s.mode (emit old)
    let data := ACFinish.file s left right (raw old.length) w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    (∀ j y, (raw old.length)[j]? = some y →
      PhysicalWords.atWord s (left ++ ws ++ right) (left.length + j) y) ∧
    ACManyBytes.received s scan data (emit old) i =
      .ok ((emit old).map (ACMany.updated scan), i + (s.stream ws).length, 0) := by
  rw [words]
  exact RefinementClose.read mode ac (both held).1 (Nat.le_trans (length old) max)
    header early late w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms needed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.split' depends on axioms: [propext] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.RefinementReserve.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementReserve
