import Spec.Vp8lTiles

/-! # The circular search for a free WebP tile table

Start at the saved hand of the table. After at most one turn an
absent group of this line has a place. A live hit leaves the hand
alone, including the case where the whole line is marked. -/

namespace Kotsubu.Spec.Vp8l.SlotSearch
open Tiles

def advance (slots pos : Nat) := if pos + 1 < slots then pos + 1 else 0

def distance (slots start i : Nat) :=
  if start ≤ i then i - start else i + slots - start

variable {slots pos k n i : Nat}

theorem inside (ok : pos < slots) : advance slots pos < slots := by
  unfold advance
  split <;> omega

theorem nearby (ok : pos < slots) (there : i < slots) : distance slots pos i < slots := by
  unfold distance
  split <;> omega

theorem closer (ok : pos < slots) (there : i < slots) (different : i ≠ pos) :
    distance slots (advance slots pos) i + 1 = distance slots pos i := by
  unfold advance distance
  split <;> split <;> split <;> omega

def search (slots : Nat) (marked : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n + 1 => if marked p then search slots marked (advance slots p) n else some p

variable {marked : Nat → Bool}

theorem occupied (ok : pos < slots) (failed : search slots marked pos n = none)
    (there : i < slots) (reached : distance slots pos i < n) : marked i := by
  induction n generalizing pos with
  | zero => omega
  | succ n ih =>
    rw [search] at failed
    split at failed
    next full =>
      by_cases same : i = pos
      · subst i; exact full
      · have := closer ok there same
        exact ih (inside ok) failed (by omega)
    next => contradiction

theorem chosen (ok : pos < slots) (found : search slots marked pos n = some i) :
    i < slots ∧ marked i = false ∧ distance slots pos i < n := by
  induction n generalizing pos with
  | zero => simp [search] at found
  | succ n ih =>
    rw [search] at found
    split at found
    next busy =>
      obtain ⟨valid, clear, less⟩ := ih (inside ok) found
      have different : i ≠ pos := by rintro rfl; simp [clear] at busy
      have := closer ok valid different
      exact ⟨valid, clear, by omega⟩
    next clear =>
      obtain rfl := Option.some.inj found
      exact ⟨ok, by simpa using clear, by simp [distance]⟩

variable {ks ms : List Nat} {t : Tables slots ks}

def find (t : Tables slots ks) (key hand : Nat) : Option (Nat × Nat) :=
  if t.slot key < slots ∧ t.group (t.slot key) = key then some (t.slot key, hand)
  else (search slots t.marked hand slots).map fun slot => (slot, advance slots slot)

theorem available (history : Requests slots ks t ms) (cap : (names ks).length ≤ slots)
    (needed : k ∈ ks) (atHand : pos < slots) :
    ∃ slot next, find t k pos = some (slot, next) ∧ next < slots ∧ Choice t k slot ∧
      (t.hit k → next = pos) ∧ (¬ t.hit k → next = advance slots slot) := by
  unfold find
  split
  next known =>
    have hit : t.hit k := known
    exact ⟨_, _, rfl, atHand, ⟨known.1, fun _ => rfl, fun no => False.elim (no hit)⟩,
      fun _ => rfl, fun no => False.elim (no hit)⟩
  next missing =>
    have absent : ¬ t.hit k := missing
    cases found : search slots t.marked pos slots with
    | none =>
      have full : ∀ i, i < slots → t.marked i :=
        fun _ hi => occupied atHand found hi (nearby atHand hi)
      exact False.elim (absent ((history.available cap needed).2.1 full))
    | some slot =>
      obtain ⟨valid, clear, _⟩ := chosen atHand found
      exact ⟨slot, _, rfl, inside valid,
        ⟨valid, fun hit => False.elim (absent hit), fun _ => clear⟩,
        fun hit => False.elim (absent hit), fun _ => rfl⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inside

/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.nearby' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nearby

/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.closer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closer

/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occupied

/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen

/-- info: 'Kotsubu.Spec.Vp8l.SlotSearch.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms available

end Kotsubu.Spec.Vp8l.SlotSearch
