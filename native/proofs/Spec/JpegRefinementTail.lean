import Spec.JpegRefinementSource

/-! # The unconsumed suffix after the last sign

Start at the cursor left by the sign operations. The rest of
the square belongs to the pending end. Resetting the bit count
and run count changes neither the remaining positions nor the
coefficient values. The suffix can also be empty. -/

namespace Kotsubu.Spec.Jpeg.RefinementTail
open ACSource Refine LaterBand

def suffix (c : Cursor) (xs : Path) : ACMany.Block := ⟨c.k, c.levels, xs⟩

def remaining (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (n : Nat) :=
  let p := ACTarget.layout scan q n
  let c := RefineProgram.play s scan (initial scan q 0) p.ops
  suffix c p.tail

variable {s : HeaderNames.Scan} {scan : Scan} {q : Nat → Int} {n : Nat}
  {c : Cursor} {e : RefineEnd.Kind} {xs : Path}

theorem valid (h : RefineClose.valid scan c e xs) : ACMany.valid scan (suffix c xs) := by
  have right := h.2.1
  have size := (position scan (RefineClose.marked c e) xs).1
  exact ⟨ACClose.validCount (WalkBits.same right 0) 0, size.symm.trans h.2.2⟩

theorem levels (scan : Scan) (c : Cursor) (e : RefineEnd.Kind) (xs : Path) (i : Nat) :
    ACMany.updated scan (suffix c xs) = (RefineClose.result scan c e xs i).levels := by
  change (walk scan { WalkBits.atBit (RefineClose.marked c e) 0 with ends := 0 } xs).levels = _
  rw [ACClose.levels, WalkBits.shift]
  rfl

theorem ready (s : HeaderNames.Scan) (q : Nat → Int)
    (order : ACTarget.band scan) (count : 0 < n ∧ n ≤ 32767) :
    ACMany.valid scan (remaining s scan q n) :=
  valid (ACTarget.valid s q 0 order count).1.2.2.2

attribute [local irreducible] ACSource.array ACMany.updated Refine.walk

theorem restored (s : HeaderNames.Scan) (q : Nat → Int)
    (order : ACTarget.band scan) (count : 0 < n ∧ n ≤ 32767) :
    ACMany.updated scan (remaining s scan q n) = array scan q scan.low := by
  have got := congrArg Cursor.levels (ACTarget.restored s q 0 order count)
  unfold LaterBand.result at got
  rw [← levels] at got
  exact got

theorem starts (s : HeaderNames.Scan) (q : Nat → Int)
    (order : ACTarget.band scan) (count : 0 < n ∧ n ≤ 32767) :
    (remaining s scan q n).first ≤ scan.last ↔ (ACTarget.layout scan q n).tail ≠ [] := by
  have done := (ready s q order count).2
  change (remaining s scan q n).first + (ACTarget.layout scan q n).tail.length = _ at done
  rw [← List.length_pos_iff]
  omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementTail.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTail.levels' depends on axioms: [propext] -/
#guard_msgs in #print axioms levels

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTail.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTail.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTail.starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms starts

end Kotsubu.Spec.Jpeg.RefinementTail
