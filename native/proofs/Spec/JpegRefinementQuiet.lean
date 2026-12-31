import Spec.JpegACTarget
import Spec.JpegACMany

/-! # Which refinement squares have no new sign

A magnitude of one at this precision is the only source of a
new sign. When that never occurs, the writer emits no skips or
sign operations. The final path consists of one position per
coefficient and one correction bit per old nonzero level. -/

namespace Kotsubu.Spec.Jpeg.RefinementQuiet
open ACChange ACSource ACGap ACEnd Refine

def quiet (scan : Scan) (q : Nat → Int) :=
  ∀ i, scan.first ≤ i → i ≤ scan.last → (q i).natAbs / 2 ^ scan.low ≠ 1

def mark : Cell → Option Bool
  | .old _ b => some b
  | _ => none

def path (xs : Nat → Cell) : Nat → Nat → Path
  | _, 0 => []
  | i, n + 1 => mark (xs i) :: path xs (i + 1) n

variable {scan : Scan} {q : Nat → Int} {xs : Nat → Cell} {i n : Nat}

theorem newSign (left : scan.first ≤ i) (right : i ≤ scan.last) :
    (∃ p, cells scan q i = .first p) ↔ (q i).natAbs / 2 ^ scan.low = 1 := by
  rw [cells, ite_eq_left ⟨left, right⟩, entry, choose]
  split
  · rename_i zero
    simp only [zero]
    simp
  · split <;> simp_all

theorem silent :
    upcoming (cells scan q) scan.first (scan.last + 1 - scan.first) = false ↔ quiet scan q := by
  rw [Bool.eq_false_iff, ne_eq, appears]
  constructor
  · intro no j left right first
    exact no ⟨j, left, by omega, (newSign left right).mpr first⟩
  · rintro no ⟨j, left, small, fresh⟩
    exact no j left (by omega) ((newSign left (by omega)).mp fresh)

theorem count (xs : Nat → Cell) (i n : Nat) : (path xs i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [path, List.length_cons, ih]

theorem agrees (no : upcoming xs i n = false) : follows xs i (path xs i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [upcoming] at no
    rw [path]
    cases here : xs i with
    | first p => simp [here] at no
    | blank =>
      rw [here] at no
      exact ⟨here, ih no⟩
    | old v b =>
      rw [here] at no
      exact ⟨⟨v, here⟩, ih no⟩

theorem writer (xs : Nat → Cell) (blocks k n : Nat) (early : Path) (short : Bool)
    (no : upcoming xs (k + early.length) n = false) :
    ACChoose.write xs blocks n k early short =
      finish (early ++ path xs (k + early.length) n) blocks := by
  induction n generalizing early with
  | zero => rw [ACChoose.write, path, List.append_nil]
  | succ n ih =>
    rw [upcoming] at no
    rw [ACChoose.write, path]
    dsimp only
    cases here : xs (k + early.length) with
    | first p => simp [here] at no
    | old v b =>
      rw [here] at no
      have next := ih (early ++ [some b]) (by simpa [Nat.add_assoc] using no)
      simpa [mark, Nat.add_assoc] using next
    | blank =>
      rw [here] at no
      have away : upcoming xs (k + early.length + 1) n = false := no
      have next := ih (early ++ [none]) (by simpa [Nat.add_assoc] using away)
      rw [Nat.add_assoc] at away
      simpa [mark, Nat.add_assoc, away] using next
/-- info: 'Kotsubu.Spec.Jpeg.RefinementQuiet.newSign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms newSign

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQuiet.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silent

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQuiet.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQuiet.agrees' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms agrees

/-- info: 'Kotsubu.Spec.Jpeg.RefinementQuiet.writer' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms writer

end Kotsubu.Spec.Jpeg.RefinementQuiet
