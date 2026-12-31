import Spec.JpegShortEnd

/-! # Reading byte-sized AC places back in a JPEG initial join

Full bands use the position modulo 64 and a separate square
cursor. In the short band three bits give the position and five
give the square. An end has the byte immediately before its band. -/

namespace Kotsubu.Spec.Jpeg.InitialPlaces

def place (low : Bool) (square k : Nat) :=
  if low then (8 * square + k + 255) % 256 else (64 * square + k) % 256

def field (low : Bool) (byte : Nat) :=
  if low then byte % 8 + 1 else byte % 64

def block (low : Bool) (kept byte : Nat) := if low then byte / 8 else kept

def gap (a b : Nat) := (b + 255 - a) % 256

theorem full {i k : Nat} (fits : k < 64) :
    field false (place false i k) = k ∧ block false i (place false i k) = i := by
  refine ⟨?_, rfl⟩
  change (64 * i + k) % 256 % 64 = k
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256), Nat.mul_add_mod, Nat.mod_eq_of_lt fits]

theorem compact {i k : Nat} (room : i < 32) (ac : 0 < k) (fits : k ≤ 8) (kept : Nat) :
    field true (place true i k) = k ∧ block true kept (place true i k) = i := by
  simp only [field, place, block, ↓reduceIte]
  omega

theorem first : place true 0 0 = 255 := by rfl

theorem preceding (i : Nat) : place true (i + 1) 0 = place true i 8 := by
  simp only [place, ↓reduceIte]
  omega

theorem distance {i k next : Nat} {low : Bool} (ordered : k < next) (fits : next ≤ 63) :
    gap (place low i k) (place low i next) = next - k - 1 := by
  cases low <;> simp only [gap, place, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem joinedGap {i k next : Nat} {low : Bool} (ordered : k < next) (fits : next ≤ 63) :
    gap (place low i k) (place low i next) % 64 = next - k - 1 := by
  rw [distance ordered fits, Nat.mod_eq_of_lt (by omega)]

attribute [local irreducible] InitialSlots.pieces

theorem body {low : Bool} {i k next : Nat} (ordered : k < next) (fits : next ≤ 63)
    (marked : Bool) (v : Int) (records : List Nat) (atSlot : Nat) :
    let zeros := gap (place low i k) (place low i next) % 64
    let slot := InitialSlots.pack marked (InitialSlots.pieces zeros v)
    ACJoined.write records atSlot slot = InitialSlots.pieces (next - (k + 1)) v := by
  dsimp only
  rw [InitialSlots.separate _ (InitialSlots.present _ _), joinedGap ordered fits]
  rw [show next - k - 1 = next - (k + 1) by omega]
/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.full' depends on axioms: [propext] -/
#guard_msgs in #print axioms full

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compact

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.first' does not depend on any axioms -/
#guard_msgs in #print axioms first

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.preceding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preceding

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms distance

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.joinedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joinedGap

/-- info: 'Kotsubu.Spec.Jpeg.InitialPlaces.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms body

end Kotsubu.Spec.Jpeg.InitialPlaces
