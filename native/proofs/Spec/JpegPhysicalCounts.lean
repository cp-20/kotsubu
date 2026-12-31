import Spec.JpegPhysicalInverse

/-! # Counting the actual high bits before building a JPEG directory

The counter loops see integers. The decoder sees meanings and
plain payloads. Establish the connection before assuming any
directory facts about the intended list. The starting facts
mention only the packed numbers and the measured counter tables. -/

namespace Kotsubu.Spec.Jpeg.PhysicalCounts
open HeaderNames PhysicalSlot

def kinds (m : Nat) (raw : List Nat) := raw.map (high m)

structure Measured (s : HeaderNames.Scan) (raw : List Nat) : Prop where
  counted : Weights.Counted (kinds s.mode raw) s.count
  room : raw.length < 2 ^ 32
  slots : Kinds.enumerated s.mode s.n s.count s.kind s.value

variable {s : HeaderNames.Scan} {m : Nat} {xs : List Input} {raw : List Nat}
  {t : Input} {x j : Nat}

theorem parts (fit : Events.fits m xs) (here : t ∈ xs) :
    let x := TokenBuffer.value m t
    high m x = t.kind ∧ low m x = t.payload := by
  obtain ⟨clean, ⟨_, shape⟩, _⟩ := fit t here
  have bound := Nat.lt_of_lt_of_le clean (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Fields.room shape).2.2.2.1)
  simp only [high, low, TokenBuffer.value, Nat.mul_comm t.kind, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt bound, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt bound, and_self]

theorem names (fit : Events.fits m xs) (same : raw = xs.map (TokenBuffer.value m)) :
    kinds m raw = xs.map Input.kind := by
  rw [kinds, same, List.map_map]
  exact List.map_congr_left (fun _ mem => (parts fit mem).1)

theorem header (seen : Measured s raw) (ready : Construction.passes s)
    (fit : Events.fits s.mode xs) (same : raw = xs.map (TokenBuffer.value s.mode)) :
    SquareBytes.Tables s xs := by
  obtain ⟨counted, room, slots⟩ := seen
  rw [names fit same] at counted
  rw [same, List.length_map] at room
  exact ⟨counted, room, slots, ready⟩

theorem used (seen : Measured s raw) (inside : j < s.n) :
    ∃ x ∈ raw, high s.mode x = s.kind j := by
  have len : (kinds s.mode raw).length < 2 ^ 32 := by simpa [kinds] using seen.room
  have member := (Tally.registered (Weights.batches seen.counted) len seen.slots).2 j inside
  exact List.mem_map.mp member

theorem unique (seen : Measured s raw) (fit : Events.fits s.mode xs)
    (same : raw = xs.map (TokenBuffer.value s.mode)) (member : x ∈ raw) :
    let k := high s.mode x
    ∃ i, i < s.n ∧ s.kind i = k ∧ Kinds.says s.mode k (s.value i) ∧
      ∀ j, j < s.n → s.kind j = k → j = i := by
  have len : (kinds s.mode raw).length < 2 ^ 32 := by simpa [kinds] using seen.room
  have used : high s.mode x ∈ kinds s.mode raw := List.mem_map.mpr ⟨x, member, rfl⟩
  have small : high s.mode x < 512 := by
    rw [same] at member
    obtain ⟨t, here, rfl⟩ := List.mem_map.mp member
    have shape := (fit t here).2.1
    rw [(parts fit here).1]
    exact (Fields.room shape.choose_spec).1
  exact (Tally.registered (Weights.batches seen.counted) len seen.slots).1 _ small used
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCounts.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parts

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCounts.names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms names

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCounts.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms header

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCounts.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCounts.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

end Kotsubu.Spec.Jpeg.PhysicalCounts
