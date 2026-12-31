import Spec.JpegInitialSlots
import Spec.JpegACChange

/-! # Initial AC words from signed JPEG coefficients

The byte stored with each place keeps the sign and two low bits
of a large coefficient. A marked slot reads the full value again.
An ordinary slot already contains the payload and its kind. -/

namespace Kotsubu.Spec.Jpeg.InitialCode
open InitialSlots

def signedAmount (v : Int) (n : Nat) : Int := if v < 0 then -(n : Int) else (n : Int)

def shifted (low : Nat) (v : Int) := signedAmount v (v.natAbs / 2 ^ low)

def byte (v : Int) := if v.natAbs < 124 then v else signedAmount v (124 + v.natAbs % 4)

def fetch (v : Int) := if (byte v).natAbs < 124 then byte v else v

def flagged (gap : Nat) (v : Int) := decide (15 < gap ∨ 124 ≤ (byte v).natAbs)

def direct (gap : Nat) (v : Int) := (16 * gap + Signed.width v) * 256 + Signed.payload v

def slot (low gap : Nat) (v : Int) : ACJoined.Slot :=
  if flagged gap v then pack true (pieces gap (shifted low (fetch v)))
  else .plain (direct gap (shifted low (byte v)))

theorem magnitude (v : Int) (n : Nat) : (signedAmount v n).natAbs = n := by
  unfold signedAmount
  split <;> simp

theorem fields (v : Int) :
    ((byte v).natAbs < 124 ↔ v.natAbs < 124) ∧ (byte v).natAbs < 128 ∧
    (byte v).natAbs % 4 = v.natAbs % 4 ∧ (byte v < 0 ↔ v < 0) := by
  unfold byte
  split
  · omega
  · rw [magnitude]
    unfold signedAmount
    split <;> omega

theorem fetched (v : Int) : fetch v = v := by
  unfold fetch
  split
  · rename_i small
    exact ite_eq_left ((fields v).1.mp small)
  · rfl

theorem trigger (gap : Nat) (v : Int) :
    flagged gap v = false ↔ gap < 16 ∧ v.natAbs < 124 := by
  have small := (fields v).1
  simp only [flagged, decide_eq_false_iff_not]
  omega

theorem scaled (low : Nat) (v : Int) :
    shifted low v * (2 : Int) ^ low = ACChange.approx low v := by
  by_cases sign : v < 0
  · simp [shifted, signedAmount, sign, ACChange.approx, ACChange.scaled, RefineStep.value,
      Int.neg_mul, Int.mul_neg, show ¬ 0 ≤ v by omega]
  · simp [shifted, signedAmount, sign, ACChange.approx, ACChange.scaled, RefineStep.value,
      show 0 ≤ v by omega]

theorem ordinary {gap : Nat} {v : Int} (near : gap < 16) (small : v.natAbs < 124) :
    pieces gap v = [direct gap v] := by
  have short : Signed.width v ≤ 8 := (Signed.category v 8).mpr (by omega)
  have exactBits := Signed.c_bits (v := v) (by omega)
  have size : (Events.amplitude v).size ≤ 8 := short
  rw [pieces, Gaps.tokens, Nat.div_eq_of_lt near, Nat.mod_eq_of_lt near]
  rw [List.replicate_zero, List.nil_append, Events.ac, ite_eq_left rfl, Fragments.put,
    ite_eq_right (Nat.not_lt.mpr size), List.map_cons, List.map_nil]
  simp only [TokenBuffer.value, Fragments.head, Fragments.whole size, Kinds.token,
    Nat.zero_mul, Nat.zero_add]
  change [(16 * gap + Signed.width v) * 256 + Signed.masked v] = [direct gap v]
  rw [exactBits, direct]

theorem unmarked {gap : Nat} {v : Int} (low : Nat) (plain : flagged gap v = false) :
    pieces gap (shifted low v) = [direct gap (shifted low (byte v))] := by
  have small := (trigger gap v).mp plain
  rw [byte, ite_eq_left small.2]
  apply ordinary small.1
  rw [shifted, magnitude]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small.2

attribute [local irreducible] direct shifted

theorem emitted (records : List Nat) (k low gap : Nat) (v : Int) :
    ACJoined.write records k (slot low gap v) = pieces gap (shifted low v) := by
  rw [slot, fetched]
  by_cases h : flagged gap v = false
  · simp [h, unmarked low h, ACJoined.write]
  · rw [ite_eq_left (by simpa using h)]
    exact separate true (present _ _) _ _

theorem asSlot (low gap : Nat) (v : Int) :
    slot low gap v = pack (flagged gap v) (pieces gap (shifted low v)) := by
  rw [slot, fetched]
  cases h : flagged gap v
  · simp [unmarked low h, pack]
  · rfl
/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.magnitude' depends on axioms: [propext] -/
#guard_msgs in #print axioms magnitude

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.fetched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fetched

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.trigger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trigger

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scaled

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordinary

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.unmarked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unmarked

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

/-- info: 'Kotsubu.Spec.Jpeg.InitialCode.asSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asSlot

end Kotsubu.Spec.Jpeg.InitialCode
