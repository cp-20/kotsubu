import Spec.JpegRefinementKept
import Spec.JpegRefinementFull

/-! # The outstanding string of the chosen refinement layout

A skip of sixteen zero levels can move the cursor past old
corrections. The writer only takes that skip if there is still
a sign ahead. This is precisely when the compacted list will
discard those earlier corrections anyway. -/

namespace Kotsubu.Spec.Jpeg.RefinementSuffix
open ACChange ACEnd ACChoose Refine RefinementFold RefinementKept

theorem tail (xs : Nat → Cell) (blocks k n : Nat) (early : Path) (short : Bool) :
    pending (collect xs (k + early.length) n) (bits early) =
      bits (write xs blocks n k early short).tail := by
  induction n generalizing k early short with
  | zero => rfl
  | succ n ih =>
    rw [write, collect]
    dsimp only
    cases here : xs (k + early.length) with
    | first p =>
      exact ih (k + early.length + 1) [] true
    | old v b =>
      have next := ih k (early ++ [some b]) short
      simp [bits, ← Nat.add_assoc] at next
      exact next
    | blank =>
      by_cases skip : zeros early = 15 ∧ upcoming xs (k + early.length + 1) n = true
      · rw [ite_eq_left skip]
        exact (resets skip.2 (bits early) []).trans (ih (k + early.length + 1) [] false)
      · rw [ite_eq_right skip]
        have next := ih k (early ++ [none]) short
        simp [bits, ← Nat.add_assoc] at next
        exact next

def body (scan : Scan) (q : Nat → Int) :=
  collect (ACSource.cells scan q) scan.first (RefinementSource.length scan)

def entries (scan : Scan) (q : Nat → Int) :=
  if (RefinementSigns.note scan q).signs = 0 then body scan q else .blank :: body scan q

theorem suffix (scan : Scan) (q : Nat → Int) (blocks : Nat) :
    pending (body scan q) [] = bits (ACTarget.layout scan q blocks).tail :=
  tail _ _ _ _ [] true

theorem append (xs : Nat → Cell) (i n : Nat) (bs : List Bool)
    (silent : upcoming xs i n = false) :
    pending (collect xs i n) bs = bs ++ pending (collect xs i n) [] := by
  induction n generalizing i bs with
  | zero => simp [collect, pending]
  | succ n ih =>
    rw [upcoming] at silent
    rw [collect]
    cases h : xs i with
    | first p => simp [h] at silent
    | blank => exact ih _ bs (by simpa [h] using silent)
    | old v b =>
      have rest : upcoming xs (i + 1) n = false := by simpa [h] using silent
      simp only [retain, List.singleton_append, correction]
      rw [List.nil_append, ih _ (bs ++ [b]) rest, ih _ [b] rest, List.append_assoc]

theorem quiet (scan : Scan) (q : Nat → Int) (bs : List Bool)
    (no : RefinementQuiet.quiet scan q) :
    pending (body scan q) bs = bs ++ bits (ACTarget.layout scan q 1).tail := by
  rw [← suffix]
  exact append _ _ _ bs (RefinementQuiet.silent.mpr no)

theorem carry (scan : Scan) (q : Nat → Int) (bs : List Bool) :
    pending (entries scan q) bs =
      (if (RefinementSigns.note scan q).signs = 0 then bs else []) ++
        bits (ACTarget.layout scan q 1).tail := by
  unfold entries
  split
  · rename_i none
    exact quiet _ _ _ (RefinementSigns.zero.mp none)
  · exact suffix scan q 1

theorem occupied {scan : Scan} (order : ACTarget.band scan) (q : Nat → Int) :
    owned (entries scan q) = ACNotes.issued (RefinementSigns.note scan q) := by
  have same : owned (body scan q) = (RefinementSigns.note scan q).signs :=
    (RefinementKept.count _ _ _).trans (RefinementCard.total order q)
  unfold entries ACNotes.issued
  split
  · exact same.trans (by assumption)
  · rw [← same]
    simp [owned, List.filter_cons, ACRank.token, Nat.add_comm 1]

theorem space {scan : Scan} (ac : ACBytes.later scan) (q : Nat → Int) :
    (entries scan q).length ≤ 64 := by
  have bound : (body scan q).length ≤ scan.last + 1 - scan.first := RefinementKept.size _ _ _
  have small := ac.1.2.1
  have first := ac.2.1
  unfold entries
  split
  · omega
  · rw [List.length_cons]
    omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.tail' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms tail

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.suffix' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.append' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quiet

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carry

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occupied

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSuffix.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms space

end Kotsubu.Spec.Jpeg.RefinementSuffix
