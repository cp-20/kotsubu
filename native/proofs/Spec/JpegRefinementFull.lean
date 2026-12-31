import Spec.JpegRefinementTail
import Spec.JpegRefinementSigns

/-! # When a sign occupies the final band position

The end path is empty precisely when the writer reaches a
new sign at the last coefficient. An intervening skip cannot
consume that coefficient. Thus the flag in the list of notes
also decides whether the current square owns part of a run. -/

namespace Kotsubu.Spec.Jpeg.RefinementFull
open ACChange ACEnd ACChoose ACLayout Refine RefinementSigns

theorem last (xs : Nat → Cell) (blocks k n : Nat) (early : Path) (short : Bool) :
    (write xs blocks (n + 1) k early short).tail = [] ↔
      ∃ p, xs (k + early.length + n) = .first p := by
  induction n generalizing k early short with
  | zero =>
    rw [write]
    dsimp only
    cases xs (k + early.length) <;> simp [write, finish, upcoming, prepend]
  | succ n ih =>
    rw [write]
    dsimp only
    cases here : xs (k + early.length) with
    | first p =>
      have tail := ih (k + early.length + 1) [] true
      simpa [prepend, Nat.add_assoc, Nat.add_comm 1 n] using tail
    | old v b =>
      have tail := ih k (early ++ [some b]) short
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using tail
    | blank =>
      by_cases skip : zeros early = 15 ∧ upcoming xs (k + early.length + 1) (n + 1) = true
      · have tail := ih (k + early.length + 1) [] false
        rw [ite_eq_left skip]
        simpa [prepend, Nat.add_assoc, Nat.add_comm 1 n] using tail
      · have tail := ih k (early ++ [none]) short
        rw [ite_eq_right skip]
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using tail

variable {scan : Scan} {q : Nat → Int} {n : Nat}

theorem empty (order : ACTarget.band scan) (q : Nat → Int) (n : Nat) :
    (ACTarget.layout scan q n).tail = [] ↔ (note scan q).full = true := by
  have left := order.1
  rw [ACTarget.layout, program,
    show scan.last + 1 - scan.first = scan.last - scan.first + 1 from by omega,
    last, List.length_nil, Nat.add_zero, Nat.add_sub_of_le left,
    RefinementQuiet.newSign left (Nat.le_refl _)]
  simp [note, fresh]

theorem pending (s : HeaderNames.Scan) (order : ACTarget.band scan) (q : Nat → Int)
    (count : 0 < n ∧ n ≤ 32767) :
    (RefinementTail.remaining s scan q n).first ≤ scan.last ↔ (note scan q).full = false := by
  rw [RefinementTail.starts s q order count, ne_eq, empty order, Bool.eq_false_iff]

theorem span (s : HeaderNames.Scan) (order : ACTarget.band scan) (q : Nat → Int)
    (count : 0 < n ∧ n ≤ 32767) (between : Nat) :
    RefinementOwner.length (note scan q).full between =
      between + (decide ((RefinementTail.remaining s scan q n).first ≤ scan.last)).toNat := by
  have same := pending s order q count
  unfold RefinementOwner.length
  cases h : (note scan q).full <;> simp [same, h]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFull.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFull.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFull.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFull.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span

end Kotsubu.Spec.Jpeg.RefinementFull
