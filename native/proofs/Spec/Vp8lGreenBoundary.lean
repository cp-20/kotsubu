import Spec.Vp8lGreenReplay

/-! # Resuming at the last complete green hit

The original group need only be the right one up to the end
of the segment. Any speculative suffix of the lookup is left
out of readRest, even if its codes would fit in the file. -/

namespace Kotsubu.Spec.Vp8l.GreenBoundary
open Cache GreenHits GreenFile GreenLookup GreenOutput GreenSegment GreenReplay

variable {c : Coding} {g : Group} {f : File} {cache : Slots} {d : Decoded}
  {ks : List Nat} {v pos i j fixed bits n : Nat}

theorem forward (r : Lookup g f i ks j) : i ≤ j := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans (Same.read_forward f _ h) ih

theorem liveBits (r : Symbols c f pos i ks j) : i ≤ j := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans (Same.read_forward f _ h) ih

theorem resumed (small : Steps.Small c) (stored : Stores c d cache)
    (size : d.cache.size = cacheSize c.cacheBits) (fit : GreenCache.Fits fixed c.cacheBits cache)
    (p : Packed ks v) (short : bits < 16) (ready : available cache v)
    (hit : Lookup g f i ks (i + bits)) (live : 0 < n) (cross : n < ks.length)
    (same : SameGroup c g d.pixels.size n) (room : d.pixels.size + n ≤ c.w * c.h) :
    let tag := entry ks.length bits
    let start := fromBit (i + bits) tag
    let pixel := first (d.pixels.size + ks.length) tag
    let kept := ks.take n
    let next := emitAll c d kept
    ∃ mid, Symbols c f pixel start kept mid ∧ Lookup g f mid (ks.drop n) (i + bits) ∧
      (∀ stop, Symbols c f pixel start kept stop → mid = stop) ∧ i ≤ mid ∧ mid ≤ i + bits ∧
      (n = 1 ∨ n = 2) ∧ next.cache = d.cache ∧
      words next = words d ++ (replay cache kept).map (GreenCache.restore fixed) ∧
      (∀ later, replay cache kept ++ ((bytes cache v ++ later).drop n) = bytes cache v ++ later) ∧
      ∀ rest, readRest c (n + rest) d f start = readRest c rest next f mid := by
  dsimp only
  obtain ⟨out, atBit⟩ := rewind (ks := ks) (out := d.pixels.size) (i := i) short
  rw [out, atBit]
  obtain ⟨mid, part, later⟩ := GreenSegment.splitAt hit (Nat.le_of_lt cross) same
  have active : Active c cache (ks.take n) := by
    intro k member
    exact ⟨GreenRun.legal small part k member, GreenOutput.live p ready k (List.mem_of_mem_take member)⟩
  have count : (ks.take n).length = n := by rw [List.length_take, Nat.min_eq_left (by omega)]
  obtain ⟨unchanged, pixels⟩ := GreenHits.series stored size active
  refine ⟨mid, part, later, fun _ h => unique part h, liveBits part, forward later,
    (crossing p live cross).1, unchanged, ?_, writeBack p (by omega) small active, ?_⟩
  · rw [pixels, restored stored small fit active]
  · intro remaining
    have next := GreenFile.rest part (d := d) rfl (by rw [count]; exact room) remaining
    rw [count] at next
    exact next
/-- info: 'Kotsubu.Spec.Vp8l.GreenBoundary.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forward

/-- info: 'Kotsubu.Spec.Vp8l.GreenBoundary.liveBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms liveBits

/-- info: 'Kotsubu.Spec.Vp8l.GreenBoundary.resumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resumed

end Kotsubu.Spec.Vp8l.GreenBoundary
