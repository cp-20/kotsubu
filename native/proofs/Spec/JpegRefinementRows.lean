import Spec.JpegRefinementAdvance

/-! # A batch of actual end and sign words

Start the physical traversal at any row. One level cursor
advances as the compacted entries are read. The expansion
uses a slot cursor instead. All calls see the same mask,
last-bit string and run records. -/

namespace Kotsubu.Spec.Jpeg.RefinementRows
open RefinementMatch RefinementPairs RefinementRow RefinementList RefinementAdvance

def readAll (scan : Scan) (o : RefinementDrain.Output) (ws : List Nat) :
    Nat → List Source → List Square → List Row → List Nat
  | pos, a :: src, x :: dst, r :: rs =>
    RefinementRow.read o ws pos x r ++
      readAll scan o ws (pos + (RefinementSuffix.entries scan a.q).length) src dst rs
  | _, _, _, _ => []

inductive Saved (scan : Scan) (o : RefinementDrain.Output) (ws : List Nat) :
    List Source → List Source → List Square → List Row → Prop where
  | nil {left} : Saved scan o ws left [] [] []
  | cons {left a x r src dst rs} (same : matchesSquare scan a x)
      (seen : observed o ws (stop scan left) x r)
      (tail : Saved scan o ws (left ++ [a]) src dst rs) :
      Saved scan o ws left (a :: src) (x :: dst) (r :: rs)

variable {scan : Scan} {o : RefinementDrain.Output} {ws : List Nat}
  {left src : List Source} {dst : List Square} {rs : List Row}

theorem pairs (seen : Saved scan o ws left src dst rs) : Pairs scan src dst := by
  induction seen with
  | nil => exact .nil
  | cons same _ _ ih => exact .cons same ih

theorem count (seen : Saved scan o ws left src dst rs) : rs.length = src.length := by
  induction seen with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

attribute [local irreducible] RefinementList.one RefinementRow.read
  ACJoined.write RefinementSuffix.entries

theorem rows (ac : ACBytes.later scan)
    (stored : RefinementPlaced.stored scan (left ++ src) o.cells o.count)
    (seen : Saved scan o ws left src dst rs) :
    readAll scan o ws (stop scan left) src dst rs =
      (ACJoined.expand ws (index o (stop scan left)) (slots (prior scan left) dst)).flatten := by
  induction seen with
  | nil => rfl
  | @cons left a x r src dst rs same seen tail ih =>
    have put := row ac same stored seen
    change RefinementRow.read o ws (stop scan left) x r =
      (ACJoined.expand ws (index o (stop scan left)) (one (prior scan left) x)).flatten at put
    have rest := ih (by simpa using stored)
    rw [readAll, ← step, rest, put, RefinementList.slots, ACJoined.splitAt, List.flatten_append,
      RefinementAdvance.count ac same stored (prior scan left), RefinementAdvance.bits same]

theorem batch (ac : ACBytes.later scan)
    (stored : RefinementPlaced.stored scan src o.cells o.count)
    (seen : Saved scan o ws [] src dst rs) :
    readAll scan o ws 0 src dst rs = (ACJoined.expand ws 0 (slots [] dst)).flatten := by
  have got := rows ac (left := []) (by simpa using stored) seen
  obtain ⟨zero, empty, first⟩ := RefinementAdvance.initial scan o
  rw [first, empty, zero] at got
  exact got
/-- info: 'Kotsubu.Spec.Jpeg.RefinementRows.pairs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms pairs

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRows.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRows.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rows

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRows.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms batch

end Kotsubu.Spec.Jpeg.RefinementRows
