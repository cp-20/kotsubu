import Spec.JpegRefinementCopied

/-! # One row of saved sign words and a possible end slot

The first signed level has one end slot before the sign
words. The compact and replacement sign paths are both read
from their observed counters and data. A quiet square owns
neither a sign nor an end, regardless of its correction bits. -/

namespace Kotsubu.Spec.Jpeg.RefinementRow
open RefinementMatch RefinementPairs RefinementCopied RefinementList

structure Row where
  extra : Nat → Nat
  signs : List Nat

def index (o : RefinementDrain.Output) (stop : Nat) :=
  ACRank.rank (ACWindow.flags o.cells) stop

def read (o : RefinementDrain.Output) (ws : List Nat) (stop : Nat)
    (x : Square) (r : Row) :=
  if x.signs.length = 0 then []
  else emit o.cells r.extra stop ws (index o stop) x.cell ++ r.signs

def observed (o : RefinementDrain.Output) (ws : List Nat) (stop : Nat)
    (x : Square) (r : Row) :=
  RefinementRead.Written x.signs r.signs ∧
    (0 < x.signs.length → copied o.cells o.string r.extra stop ws (index o stop) x.cell)

variable {o : RefinementDrain.Output} {ws : List Nat} {x : Square} {r : Row}
  {scan : Scan} {a : Source} {left right : List Source}

theorem rank (ac : ACBytes.later scan)
    (seen : RefinementPlaced.stored scan left o.cells (levels scan left).length) (run : Nat) :
    index o (levels scan left).length = (RefinementPlaced.state scan left run).index :=
  (RefinementPlaced.cursor ac seen run).symm

theorem signs (same : matchesSquare scan a x) (seen : RefinementRead.Written x.signs r.signs)
    (ws : List Nat) (i : Nat) :
    r.signs = (ACJoined.expand ws i (x.signs.map RefinementSlots.slot)).flatten := by
  rw [RefinementSlots.all]
  exact RefinementRead.exactWords seen same.2.2.2.1

attribute [local irreducible] ACJoined.write RefinementCopied.emit RefinementFold.pending
  RefinementSlots.slot index

theorem row (ac : ACBytes.later scan) (same : matchesSquare scan a x)
    (stored : RefinementPlaced.stored scan (left ++ right) o.cells o.count)
    (seen : observed o ws (levels scan left).length x r) :
    let l := levels scan left
    let bs := RefinementFold.pending l []
    read o ws l.length x r = (ACJoined.expand ws (index o l.length) (one bs x)).flatten := by
  have small := RefinementPlaced.bound ac stored
  have len : o.count = (levels scan left).length + (levels scan right).length := by
    simpa only [levels, List.flatMap_append, List.length_append] using stored.2.1
  have prefixCells : RefinementFold.placed o.cells (levels scan left ++ levels scan right) := by
    simpa only [levels, List.flatMap_append] using stored.2.2
  dsimp only
  rw [read, one]
  split
  · rfl
  · rename_i has
    rw [ACJoined.expand, List.flatten_cons,
      earlier prefixCells (by omega) (seen.2 (Nat.pos_of_ne_zero has)), signs same seen.1 ws (_ + 1)]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementRow.rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rank

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRow.signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signs

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRow.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row

end Kotsubu.Spec.Jpeg.RefinementRow
