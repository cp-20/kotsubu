import Spec.JpegRefinementCarried

/-! # Pending squares for an arbitrary refinement batch

Track the outstanding squares in source order. Each quiet
square joins the end. Each square with new signs replaces
the previous list by its own tail, if any. The last such
replacement is enough to determine the whole result. -/

namespace Kotsubu.Spec.Jpeg.RefinementQueue
open RefinementMatch (Source)
open RefinementLast RefinementRemainder RefinementCarried

def step (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (a : Source) :=
  if (RefinementSigns.note scan a.q).signs = 0 then old ++ [RefinementSource.block scan a.q]
  else RefinementPending.run s scan a.q []

def remaining (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (src : List Source) :=
  src.foldl (step s scan) old

variable {scan : Scan} {src : List Source} {a : Source}

theorem partition (scan : Scan) (src : List Source) :
    quiet scan src ∨ ∃ prev a rest, src = prev ++ a :: rest ∧ signed scan a ∧ quiet scan rest := by
  induction src with
  | nil => exact .inl (by simp [quiet])
  | cons b src ih =>
    rcases ih with none | ⟨prev, a, rest, rfl, has, no⟩
    · by_cases chosen : RefinementQuiet.quiet scan b.q
      · exact .inl (List.forall_mem_cons.mpr ⟨chosen, none⟩)
      · exact .inr ⟨[], b, src, rfl, chosen, none⟩
    · exact .inr ⟨b :: prev, a, rest, rfl, has, no⟩

theorem join (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (left right : List Source) :
    remaining s scan old (left ++ right) = remaining s scan (remaining s scan old left) right := by
  simp [remaining]

theorem quietBatch (s : HeaderNames.Scan) (old : List ACMany.Block) (no : quiet scan src) :
    remaining s scan old src = more scan old src := by
  induction src generalizing old with
  | nil => simp [remaining, more, RefinementSquares.blocks, targets]
  | cons b src ih =>
    obtain ⟨first, later⟩ := List.forall_mem_cons.mp no
    change remaining s scan (step s scan old b) src = _
    rw [step, ite_eq_left (RefinementSigns.zero.mpr first), ih _ later]
    simp [more, targets, RefinementSquares.blocks]

theorem signedBatch (s : HeaderNames.Scan) (old : List ACMany.Block) (prev : List Source)
    (has : signed scan a) (no : quiet scan src) :
    remaining s scan old (prev ++ a :: src) = RefinementPending.run s scan a.q (targets src) := by
  rw [join]
  change remaining s scan (step s scan (remaining s scan old prev) a) src = _
  rw [step, ite_eq_right (Nat.ne_of_gt (sign has)), quietBatch s _ no, more]
  unfold RefinementPending.run
  split <;> simp [RefinementSquares.blocks]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementQueue.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms partition

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQueue.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQueue.quietBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quietBatch

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQueue.signedBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signedBatch

end Kotsubu.Spec.Jpeg.RefinementQueue
