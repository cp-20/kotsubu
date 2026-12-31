import Spec.Vp8lGreenLookup

/-! # Logical pixels of a physical three-byte green write

Every lookup reads three slots. Only the requested colors advance
the cursor. The remaining bytes come from the reserved slot zero,
and are excluded from the decoded output. -/

namespace Kotsubu.Spec.Vp8l.GreenOutput
open Cache GreenLookup GreenCache

def bytes (cache : Slots) (v : Nat) := (places v).map fun i => channel (cache i) 1
def available (cache : Slots) (v : Nat) := ∀ i ∈ places v, cache i ≠ unwritten
def colors (d : Decoded) (ks : List Nat) := ks.map fun k => argb d.cache[k]!
def restoreAt (fixed : Nat) (cache : Slots) (v tag : Nat) :=
  ((bytes cache v).take (count tag)).map (restore fixed)

variable {fixed bits v : Nat} {ks : List Nat} {cache : Slots} {c : Coding} {d : Decoded}

theorem room (cache : Slots) (v : Nat) : (bytes cache v).length = 3 := by
  rw [bytes, List.length_map]
  rfl

theorem padding (packed : Packed ks v) (small : bits < 16) (cache : Slots) :
    (bytes cache v).drop (count (entry ks.length bits)) =
      List.replicate (3 - ks.length) (channel (cache 0) 1) := by
  rw [bytes, (GreenLookup.tag _ _ small).1, ← List.map_drop, (slots packed).2.2, List.map_replicate]

theorem live (packed : Packed ks v) (ready : available cache v)
    (k : Nat) (member : k ∈ ks) : cache (1 + k) ≠ unwritten := by
  have inWord : 1 + k ∈ (places v).take ks.length := by
    rw [(slots packed).2.1]
    exact List.mem_map_of_mem member
  exact ready _ (List.mem_of_mem_take inWord)

theorem result (packed : Packed ks v) (small : bits < 16)
    (ready : available cache v) (limit : ∀ i ∈ ks, i < cacheSize c.cacheBits)
    (fit : GreenCache.Fits fixed c.cacheBits cache) (stored : Stores c d cache) :
    restoreAt fixed cache v (entry ks.length bits) = colors d ks := by
  rw [restoreAt, bytes, (GreenLookup.tag _ _ small).1, ← List.map_take,
    (slots packed).2.1, List.map_map, List.map_map, colors]
  apply List.map_congr_left
  intro i hi
  have written := live packed ready i hi
  have valid := limit i hi
  change read fixed (cache (1 + i)) = _
  rw [fit i valid written, ← (stored i valid).1, simple, ite_eq_right written]
/-- info: 'Kotsubu.Spec.Vp8l.GreenOutput.room' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Vp8l.GreenOutput.padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms padding

/-- info: 'Kotsubu.Spec.Vp8l.GreenOutput.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms live

/-- info: 'Kotsubu.Spec.Vp8l.GreenOutput.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms result

end Kotsubu.Spec.Vp8l.GreenOutput
