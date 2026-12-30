import Spec.Vp8lReads

/-! # The cache of a lossless WebP loop

The loop uses one extra slot and a marker for a slot which has not been
written. The ordinary reader and the definition use zero there. See
PLACE_HAS, PLACES_HAVE and RECENT_HAVE in vp8l-follow.h. -/

namespace Kotsubu.Spec.Vp8l.Cache

open Kotsubu.Spec.Vp8l.Steps StepsFollowed

abbrev Slots := Nat → Nat
def unwritten : Nat := 0x22b54b95

def hash (bits v : Nat) := (0x1e35a7bd * v % 2 ^ 32) / 2 ^ (32 - bits)

/-- leave_loop shifts the entries and replaces the marker by zero. -/
def simple (cache : Slots) (k : Nat) :=
  if cache (1 + k) = unwritten then 0 else cache (1 + k)

/-- An entry that has been filled is at the hash of its value. -/
def Stores (c : Coding) (d : Decoded) (cache : Slots) : Prop :=
  ∀ k, k < cacheSize c.cacheBits →
    simple cache k = argb d.cache[k]! ∧
    (cache (1 + k) ≠ unwritten → hash c.cacheBits (cache (1 + k)) = k)

def Starts (bits : Nat) (cache : Slots) : Prop :=
  ∀ k, k < cacheSize bits → cache (1 + k) = unwritten ∨ k = 0 ∧ cache 1 = 0

def put (bits : Nat) (cache : Slots) (v : Nat) : Slots :=
  fun k => if k = 1 + hash bits v then v else cache k

variable {c : Coding} {d : Decoded} {s : State} {cache : Slots} {k bits v : Nat}

theorem Starts.empty (h : Starts bits cache) (k : Nat) (hk : k < cacheSize bits) :
    simple cache k = 0 := by
  rcases h k hk with a | ⟨rfl, a⟩
  · simp [simple, a]
  · simp [simple, a]

theorem Starts.stores (h : Starts c.cacheBits cache) (a : At c d s)
    (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = 0) : Stores c d cache := by
  intro i hi
  have hc := a.cache i (by rw [a.size]; exact hi)
  refine ⟨by rw [h.empty i hi, ← hc, empty i hi], ?_⟩
  intro written
  rcases h i hi with e | ⟨rfl, e⟩
  · exact absurd e written
  · simp [e, hash]

/-- Each literal or copied pixel updates the same entry as Decoded.push.
    The marker color itself goes to the ordinary reader. -/
theorem Stores.push (h : Stores c d cache) (size : d.cache.size = cacheSize c.cacheBits)
    (color : Color) (ok : argb color ≠ unwritten) :
    Stores c (d.push c color) (put c.cacheBits cache (argb color)) := by
  intro i hi
  have valid : i < d.cache.size := by rw [size]; exact hi
  have index : hash c.cacheBits (argb color) = cacheIndex c.cacheBits color := rfl
  by_cases e : i = cacheIndex c.cacheBits color
  · subst i
    simp [simple, put, index, ok, Decoded.push, valid]
  · obtain ⟨same, placed⟩ := h i hi
    have rest : put c.cacheBits cache (argb color) (1 + i) = cache (1 + i) := by simp [put, index, e]
    refine ⟨?_, by rw [rest]; exact placed⟩
    rw [simple, rest]
    change simple cache i = _
    rw [same]
    simp [Decoded.push, Array.getElem!_eq_getD, Ne.symm e]

theorem Stores.leave (h : Stores c d cache) (a : At c d s) (hk : k < cacheSize c.cacheBits) :
    simple cache k = s.stepsCache (280 + k) :=
  (h k hk).1.trans (a.cache k (by rw [a.size]; exact hk)).symm

/-- A hit consumes its green codeword and changes no entry in the loop. -/
theorem Stores.hit (h : Stores c d cache) (a : At c d s) (hk : k < cacheSize c.cacheBits)
    (found : cache (1 + k) ≠ unwritten) (green : s.steps.part = 0)
    (any : Any) (width more there near : Nat) :
    stepsSymbol any s (280 + k) width more there near =
      stepsPush any { s with steps := { s.steps with «at» := (s.steps.«at» + width) % 2 ^ 32 } }
        (cache (1 + k)) there ∧
    put c.cacheBits cache (cache (1 + k)) = cache := by
  constructor
  · rw [green_cached any s _ _ _ _ _ green (by omega), ← h.leave a hk, simple, ite_eq_right found]
  · funext i
    rw [put, (h k hk).2 found]
    split
    · subst i; rfl
    · rfl

/-- Even a lookup of an unwritten slot gives the right color on resumption.
    In particular, index zero and a zero stored there are different cases. -/
theorem Stores.miss (h : Stores c d cache) (a : At c d s) (hk : k < cacheSize c.cacheBits)
    (blank : cache (1 + k) = unwritten) :
    s.stepsCache (280 + k) = 0 ∧ simple cache k = 0 := by
  rw [← h.leave a hk, simple, ite_eq_left blank]
  exact ⟨rfl, rfl⟩

/-- Every color from the most recent replacement to the cursor is in
    the loop's cache. Positions are pixel numbers, including earlier laps. -/
def Recent (bits : Nat) (cache : Slots) (picture : Nat → Nat) (first stop : Nat) : Prop :=
  ∀ i, first ≤ i → i < stop →
    picture i ≠ unwritten ∧ cache (1 + hash bits (picture i)) = picture i

def fresh (bits : Nat) (cache : Slots) (v first stop : Nat) :=
  let old := cache (1 + hash bits v)
  if old = v ∨ old = unwritten then first else stop

variable {picture : Nat → Nat} {first stop : Nat}

theorem Recent.next (r : Recent bits cache picture first stop) (ok : picture stop ≠ unwritten) :
    Recent bits (put bits cache (picture stop)) picture (fresh bits cache (picture stop) first stop) (stop + 1) := by
  intro i past left
  by_cases e : i = stop
  · subst i; exact ⟨ok, by simp [put]⟩
  have earlier : i < stop := by omega
  dsimp only [fresh] at past
  split at past
  next stays =>
    obtain ⟨known, atPlace⟩ := r i past earlier
    refine ⟨known, ?_⟩
    unfold put
    split
    next clash =>
      rw [← clash, atPlace] at stays
      exact (stays.resolve_right known).symm
    · exact atPlace
  next => omega

theorem Recent.copy (r : Recent bits cache picture first stop) (distance : Nat)
    (positive : 0 < distance) (within : first + distance ≤ stop)
    (source : picture stop = picture (stop - distance)) :
    Recent bits cache picture first (stop + 1) ∧
    put bits cache (picture stop) = cache ∧
    fresh bits cache (picture stop) first stop = first := by
  obtain ⟨ok, present⟩ := r (stop - distance) (by omega) (by omega)
  rw [← source] at ok present
  have same : put bits cache (picture stop) = cache := by
    funext i
    unfold put
    split
    · subst i; exact present.symm
    · rfl
  have beginRow : fresh bits cache (picture stop) first stop = first := by simp [fresh, present]
  have next := r.next ok
  rw [same, beginRow] at next
  exact ⟨next, same, beginRow⟩

/-- A run can be longer than its distance. Pixels already copied in this
    run are valid sources for the remaining ones. -/
theorem Recent.run (r : Recent bits cache picture first stop) (distance count : Nat)
    (positive : 0 < distance) (within : first + distance ≤ stop)
    (copies : ∀ i, stop ≤ i → i < stop + count → picture i = picture (i - distance)) :
    Recent bits cache picture first (stop + count) := by
  induction count with
  | zero => exact r
  | succ n ih =>
    have prev := ih (fun i lo hi => copies i lo (by omega))
    exact (prev.copy distance positive (by omega) (copies _ (by omega) (by omega))).1

end Kotsubu.Spec.Vp8l.Cache
