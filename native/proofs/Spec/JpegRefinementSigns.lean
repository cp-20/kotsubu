import Spec.JpegRefinementSource
import Spec.JpegRefinementOwner

/-! # The signs counted in a refinement batch

Count a new sign exactly when the magnitude divided by the
scale is one. The last such position decides whether the
square itself still needs a pending end. These are the two
fields that the end-record loop observes. -/

namespace Kotsubu.Spec.Jpeg.RefinementSigns
open RefinementQuiet RefinementSource

def fresh (scan : Scan) (q : Nat → Int) (i : Nat) :=
  decide ((q i).natAbs / 2 ^ scan.low = 1)

def slots (scan : Scan) (q : Nat → Int) :=
  (List.range (length scan)).filter fun i => fresh scan q (scan.first + i)

def note (scan : Scan) (q : Nat → Int) : ACNotes.Block :=
  ⟨(slots scan q).length, fresh scan q scan.last⟩

variable {scan : Scan} {q : Nat → Int} {i : Nat}

theorem contains :
    i ∈ slots scan q ↔ scan.first + i ≤ scan.last ∧ (q (scan.first + i)).natAbs / 2 ^ scan.low = 1 := by
  rw [slots, List.mem_filter, List.mem_range, fresh, decide_eq_true_eq, length]
  omega

theorem zero : (note scan q).signs = 0 ↔ quiet scan q := by
  change (slots scan q).length = 0 ↔ _
  rw [List.length_eq_zero_iff]
  constructor
  · intro empty j left right mag
    have inside : j - scan.first ∈ slots scan q := by
      rw [contains, Nat.add_sub_of_le left]
      exact ⟨right, mag⟩
    simp [empty] at inside
  · intro no
    cases eq : slots scan q with
    | nil => rfl
    | cons i rest =>
      have inside : i ∈ slots scan q := by rw [eq]; simp
      obtain ⟨right, first⟩ := contains.mp inside
      exact (no _ (by omega) right first).elim

theorem small (order : ACTarget.band scan) (ac : 0 < scan.first) (q : Nat → Int) :
    (note scan q).signs ≤ 63 := by
  have bound := List.length_filter_le (fun i => fresh scan q (scan.first + i)) (List.range (length scan))
  rw [List.length_range, length] at bound
  have last := order.2.1
  change (slots scan q).length ≤ 63
  exact Nat.le_trans bound (by omega)

theorem full (order : ACTarget.band scan) :
    (note scan q).full = true ↔ scan.last - scan.first ∈ slots scan q := by
  have left := order.1
  rw [contains, Nat.add_sub_of_le left, note]
  simp [fresh]

theorem pending (order : ACTarget.band scan) (no : quiet scan q) : (note scan q).full = false := by
  simp [note, fresh, no scan.last order.1 (Nat.le_refl _)]

theorem sequence {targets : List (Nat → Int)} :
    RefinementOwner.quiet (targets.map (note scan)) ↔ ∀ q ∈ targets, quiet scan q := by
  constructor
  · intro none q member
    exact zero.mp (none _ (List.mem_map_of_mem member))
  · intro none b member
    obtain ⟨q, inside, rfl⟩ := List.mem_map.mp member
    exact zero.mpr (none q inside)
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contains

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.pending' depends on axioms: [propext] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSigns.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequence

end Kotsubu.Spec.Jpeg.RefinementSigns
