import Spec.Vp8lGreenSegment

/-! # Individual hits repeated at a group boundary

finish_segment masks the slot to eleven bits and writes a
single byte each time. Its live stores coincide with the
earlier packed write, including a partial final entry. -/

namespace Kotsubu.Spec.Vp8l.GreenReplay
open Cache GreenCache GreenLookup GreenOutput GreenFile GreenHits

def site (k : Nat) := 1 + ((280 + k - 280) &&& 2047)
def replay (cache : Slots) (ks : List Nat) := ks.map fun k => channel (cache (site k)) 1

variable {c : Coding} {cache : Slots} {d : Decoded} {ks : List Nat}
  {n v k fixed : Nat}

theorem place (small : Steps.Small c) (valid : k < cacheSize c.cacheBits) : site k = 1 + k := by
  have most : cacheSize c.cacheBits ≤ 2 ^ 11 := by
    unfold cacheSize
    split
    · omega
    · exact Nat.pow_le_pow_right (by omega) small.cache
  rw [site, Nat.add_sub_cancel_left, show (2047 : Nat) = 2 ^ 11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem sameBytes (p : Packed ks v) (bound : n ≤ ks.length)
    (small : Steps.Small c) (ok : Active c cache (ks.take n)) :
    (bytes cache v).take n = replay cache (ks.take n) := by
  have all : (bytes cache v).take ks.length = ks.map fun k => channel (cache (1 + k)) 1 := by
    rw [bytes, ← List.map_take, (slots p).2.1, List.map_map]
    rfl
  have part := congrArg (List.take n) all
  rw [List.take_take, Nat.min_eq_left bound, ← List.map_take] at part
  rw [part, replay]
  apply List.map_congr_left
  intro i hi
  rw [place small (ok i hi).1]

theorem restored (stored : Stores c d cache) (small : Steps.Small c)
    (fit : GreenCache.Fits fixed c.cacheBits cache) (ok : Active c cache ks) :
    (replay cache ks).map (restore fixed) = colors d ks := by
  rw [replay, List.map_map, colors]
  apply List.map_congr_left
  intro i hi
  obtain ⟨valid, seen⟩ := ok i hi
  change read fixed (cache (site i)) = _
  rw [place small valid, fit i valid seen, ← (stored i valid).1, simple, ite_eq_right seen]

theorem writeBack (p : Packed ks v) (bound : n ≤ ks.length)
    (small : Steps.Small c) (ok : Active c cache (ks.take n)) (later : List Nat) :
    replay cache (ks.take n) ++ ((bytes cache v ++ later).drop n) = bytes cache v ++ later := by
  rw [← sameBytes p bound small ok]
  have room' : n ≤ (bytes cache v).length := by
    rw [room]
    exact Nat.le_trans bound (GreenWrites.length p).2
  have taken : (bytes cache v ++ later).take n = (bytes cache v).take n := List.take_append_of_le_length room'
  rw [← taken, List.take_append_drop]
/-- info: 'Kotsubu.Spec.Vp8l.GreenReplay.place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms place

/-- info: 'Kotsubu.Spec.Vp8l.GreenReplay.sameBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sameBytes

/-- info: 'Kotsubu.Spec.Vp8l.GreenReplay.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Vp8l.GreenReplay.writeBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms writeBack

end Kotsubu.Spec.Vp8l.GreenReplay
