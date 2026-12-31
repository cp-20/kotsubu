import Spec.JpegACEnd

/-! # Turning the levels in a refinement square into instructions

Skip sixteen zeros at a time, but only if a new coefficient
still follows. Corrections on the way do not count as zeros.
A sign after a full skip has a separate correction sequence. -/

namespace Kotsubu.Spec.Jpeg.ACChoose
open ACChange ACGap ACLayout ACEnd Refine LaterBand

def join (short : Bool) (path : Path) :=
  short && decide ((bits path).length ≤ 13)

theorem joined (short : Bool) (path : Path) :
    join short path = true ↔ short = true ∧ (bits path).length ≤ 13 := by simp [join]

def write (xs : Nat → Cell) (blocks : Nat) :
    Nat → Nat → Path → Bool → Plan
  | 0, _, path, _ => finish path blocks
  | n + 1, k, path, short =>
    let i := k + path.length
    match xs i with
    | .first p =>
      prepend ⟨path, .fresh p (join short path)⟩ (write xs blocks n (i + 1) [] true)
    | .old _ b => write xs blocks n k (path ++ [some b]) short
    | .blank =>
      if zeros path = 15 ∧ upcoming xs (i + 1) n = true then
        prepend ⟨path, .skip⟩ (write xs blocks n (i + 1) [] false)
      else write xs blocks n k (path ++ [none]) short

def ready (xs : Nat → Cell) (k n : Nat) (path : Path) :=
  upcoming xs (k + path.length) n = true → zeros path < 16

theorem fits {scan : Scan} {xs blocks} (count : 0 < blocks ∧ blocks ≤ 32767)
    (n k : Nat) (path : Path) (short : Bool)
    (gap : follows xs k path) (room : k + path.length + n = scan.last + 1)
    (small : ready xs k n path) :
    Fits scan xs k 0 (write xs blocks n k path short) := by
  induction n generalizing k path short with
  | zero =>
    rw [write]
    exact chosen gap room count
  | succ n ih =>
    rw [write]
    dsimp only
    unfold ready at small
    rw [upcoming] at small
    cases cell : xs (k + path.length) with
    | first p =>
      rw [cell] at small
      refine .more ⟨gap, by change k + path.length ≤ scan.last; omega, cell, small rfl, ?_⟩ ?_
      · simp [join]
      · exact ih _ _ _ trivial (by simp; omega) (by simp [ready, zeros])
    | old v b =>
      rw [cell] at small
      obtain ⟨extended, eq, _⟩ := known gap cell
      refine ih _ _ _ extended (by simp; omega) ?_
      unfold ready
      rw [eq, List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact small
    | blank =>
      rw [cell] at small
      dsimp only
      split
      next cut =>
        obtain ⟨full, later⟩ := cut
        obtain ⟨j, lo, hi, _⟩ := appears.mp later
        refine .more ⟨gap, by change k + path.length < scan.last; omega, cell, full⟩ ?_
        exact ih _ _ _ trivial (by simp; omega) (by simp [ready, zeros])
      next keep =>
        obtain ⟨extended, eq, _⟩ := zero gap cell
        refine ih _ _ _ extended (by simp; omega) ?_
        unfold ready
        rw [eq, List.length_append, List.length_singleton, ← Nat.add_assoc]
        intro later
        have few := small later
        have notFull : zeros path ≠ 15 := fun full => keep ⟨full, later⟩
        omega

def program (scan : Scan) (xs : Nat → Cell) (blocks : Nat) :=
  write xs blocks (scan.last + 1 - scan.first) scan.first [] true

theorem complete {scan : Scan} {xs blocks} (order : scan.first ≤ scan.last)
    (count : 0 < blocks ∧ blocks ≤ 32767) : Fits scan xs scan.first 0 (program scan xs blocks) :=
  fits count _ _ _ _ trivial (by simp; omega) (by simp [ready, zeros])

/-- info: 'Kotsubu.Spec.Jpeg.ACChoose.joined' depends on axioms: [propext] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.ACChoose.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.ACChoose.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Jpeg.ACChoose
