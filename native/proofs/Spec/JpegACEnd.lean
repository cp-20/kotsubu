import Spec.JpegACLayout

/-! # Choosing the end of a JPEG refinement square

Do not emit a symbol when the last new coefficient filled the
band. Otherwise use a short end if possible, or a run followed
by raw correction bits. The remaining squares of a run can each
supply their own corrections without another end code. -/

namespace Kotsubu.Spec.Jpeg.ACEnd
open ACChange ACGap ACLayout Refine LaterBand

def upcoming (xs : Nat → Cell) : Nat → Nat → Bool
  | _, 0 => false
  | i, n + 1 =>
    match xs i with
    | .first _ => true
    | _ => upcoming xs (i + 1) n

theorem appears {xs i n} :
    upcoming xs i n = true ↔ ∃ j, i ≤ j ∧ j < i + n ∧ ∃ p, xs j = .first p := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨j, lo, hi, _⟩; omega
  | succ n ih =>
    rw [upcoming]
    constructor
    · intro flag
      cases a : xs i with
      | first p => exact ⟨i, Nat.le_refl _, by omega, p, a⟩
      | blank | old =>
        rw [a] at flag
        obtain ⟨j, lo, hi, h⟩ := (ih (i := i + 1)).mp flag
        exact ⟨j, by omega, by omega, h⟩
    · rintro ⟨j, lo, hi, h⟩
      by_cases here : j = i
      · subst j
        obtain ⟨p, a⟩ := h
        rw [a]
      have more := (ih (i := i + 1)).mpr ⟨j, by omega, by omega, h⟩
      cases xs i <;> simp [more]

def kind (path : Path) (blocks : Nat) : RefineEnd.Kind :=
  if path.isEmpty then .covered
  else if blocks = 1 ∧ (bits path).length ≤ 13 then .packed
  else .run blocks

def finish (path : Path) (blocks : Nat) : Plan := ⟨[], kind path blocks, path⟩

theorem chosen {scan : Scan} {xs k path blocks}
    (gap : follows xs k path) (endHere : k + path.length = scan.last + 1)
    (count : 0 < blocks ∧ blocks ≤ 32767) :
    Fits scan xs k 0 (finish path blocks) := by
  refine .endAt gap endHere ?_
  unfold kind
  split
  next empty =>
    have h : path = [] := List.isEmpty_iff.mp empty
    subst path
    simp at endHere
    exact .inl (by omega)
  next used =>
    have length : 0 < path.length := by cases path <;> simp_all
    split
    next short => exact ⟨by omega, rfl, short.2⟩
    next => exact ⟨by omega, rfl, count⟩

theorem inherited {scan : Scan} {xs k path pending}
    (gap : follows xs k path) (endHere : k + path.length = scan.last + 1)
    (live : 0 < pending) :
    Fits scan xs k pending ⟨[], .covered, path⟩ :=
  .endAt gap endHere (.inr live)

theorem lastSign (blocks : Nat) : LaterBand.words 2 (finish [] blocks) = [] := by
  simp [LaterBand.words, finish, kind, RefineProgram.inputs, RefineEnd.words, bits,
    CorrectionString.tokens, CorrectionString.put]

theorem packed {path blocks} (used : path ≠ []) (single : blocks = 1)
    (short : (bits path).length ≤ 13) :
    (finish path blocks).endKind = .packed := by
  cases path <;> simp_all [finish, kind]

theorem separate {path blocks} (used : path ≠ [])
    (long : blocks ≠ 1 ∨ 13 < (bits path).length) :
    (finish path blocks).endKind = .run blocks := by
  cases path with
  | nil => contradiction
  | cons x path =>
    have miss : ¬(blocks = 1 ∧ (bits (x :: path)).length ≤ 13) := by omega
    simp [finish, kind, miss]

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.appears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms appears

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.inherited' does not depend on any axioms -/
#guard_msgs in #print axioms inherited

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.lastSign' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms lastSign

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.packed' depends on axioms: [propext] -/
#guard_msgs in #print axioms packed

/-- info: 'Kotsubu.Spec.Jpeg.ACEnd.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms separate

end Kotsubu.Spec.Jpeg.ACEnd
