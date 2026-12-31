import Spec.Vp8lGreenWrites

/-! # Serial decoding of hits from a green lookup

The specification writes every pixel back to the cache. A
populated slot holds a color that hashes to that very slot.
So later hits of the same lookup can use the earlier snapshot. -/

namespace Kotsubu.Spec.Vp8l.GreenHits
open Cache GreenOutput

def Active (c : Coding) (cache : Slots) (ks : List Nat) : Prop :=
  ∀ k ∈ ks, k < cacheSize c.cacheBits ∧ cache (1 + k) ≠ unwritten

def emit (c : Coding) (d : Decoded) (k : Nat) := d.push c d.cache[k]!

def emitAll (c : Coding) : Decoded → List Nat → Decoded
  | d, [] => d
  | d, k :: ks => emitAll c (emit c d k) ks

def words (d : Decoded) := d.pixels.toList.map argb

variable {c : Coding} {cache : Slots} {ls : List GreenWrites.Look}
  {ks : List Nat} {k : Nat} {d : Decoded}

theorem active (calls : GreenWrites.Calls c cache ls ks) : Active c cache ks := by
  induction calls with
  | nil => simp [Active]
  | @cons ks v n ls rest p _ ready limit _ ih =>
    intro i member
    rcases List.mem_append.mp member with h | h
    · exact ⟨limit i h, live p ready i h⟩
    · exact ih i h

theorem index (stored : Stores c d cache) (valid : k < cacheSize c.cacheBits)
    (found : cache (1 + k) ≠ unwritten) : cacheIndex c.cacheBits d.cache[k]! = k := by
  change hash c.cacheBits (argb d.cache[k]!) = k
  rw [← (stored k valid).1, simple, ite_eq_right found]
  exact (stored k valid).2 found

theorem unchanged (stored : Stores c d cache) (valid : k < cacheSize c.cacheBits)
    (found : cache (1 + k) ≠ unwritten) (size : d.cache.size = cacheSize c.cacheBits) :
    (emit c d k).cache = d.cache := by
  have hk : k < d.cache.size := by rw [size]; exact valid
  unfold emit Decoded.push
  simp only [index stored valid found]
  apply Array.ext
  · exact Array.size_setIfInBounds
  · intro i hi old
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem hi, ← Array.getElem?_eq_getElem old,
      Array.getElem?_setIfInBounds]
    by_cases e : k = i
    · subst i
      simp [hk]
    · simp [e]

theorem series (stored : Stores c d cache) (size : d.cache.size = cacheSize c.cacheBits)
    (ok : Active c cache ks) :
    (emitAll c d ks).cache = d.cache ∧
    words (emitAll c d ks) = words d ++ colors d ks := by
  induction ks generalizing d with
  | nil => simp [emitAll, colors]
  | cons k ks ih =>
    obtain ⟨valid, found⟩ := ok k (by simp)
    have same := unchanged stored valid found size
    have next : Stores c (emit c d k) cache := by
      unfold Stores
      rw [same]
      exact stored
    have after : Active c cache ks := fun i h => ok i (List.mem_cons_of_mem _ h)
    obtain ⟨kept, pixels⟩ := ih next (by rw [same]; exact size) after
    rw [emitAll, kept, same, pixels, colors, colors, same]
    simp [words, emit, Decoded.push]
/-- info: 'Kotsubu.Spec.Vp8l.GreenHits.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active

/-- info: 'Kotsubu.Spec.Vp8l.GreenHits.index' does not depend on any axioms -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Vp8l.GreenHits.unchanged' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms unchanged

/-- info: 'Kotsubu.Spec.Vp8l.GreenHits.series' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms series

end Kotsubu.Spec.Vp8l.GreenHits
