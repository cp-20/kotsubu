import Spec.JpegSquareBytes

/-! # Reading the corrections in a refinement scan

A zero place has no bit. Each previously known level has one
bit, in order of position, with a one moving the value farther
from zero. A run can end at the next free place or at the end
of the band. -/

namespace Kotsubu.Spec.Jpeg.Refine
open Writer

abbrev Path := List (Option Bool)

def bits (xs : Path) := xs.filterMap id

def zeros : Path → Nat
  | [] => 0
  | none :: xs => zeros xs + 1
  | some _ :: xs => zeros xs

def update (low : Nat) (v : Int) (b : Bool) :=
  v + v.sign * ((b.toNat : Int) * 2 ^ low)

def step (scan : Scan) (c : Cursor) : Option Bool → Cursor
  | none => { c with k := c.k + 1 }
  | some b => { c with bit := c.bit + 1 }.put (update scan.low c.levels[c.k]! b)

def walk (scan : Scan) (c : Cursor) (xs : Path) := xs.foldl (step scan) c

inductive Valid (scan : Scan) : Cursor → Path → Prop where
  | nil {c} : Valid scan c []
  | empty {c xs} : c.k ≤ scan.last → c.levels[c.k]! = 0 →
      Valid scan (step scan c none) xs → Valid scan c (none :: xs)
  | known {c xs b} : c.k ≤ scan.last → c.levels[c.k]! ≠ 0 →
      Valid scan (step scan c (some b)) xs → Valid scan c (some b :: xs)

def stop (scan : Scan) (c : Cursor) (left : Nat) :=
  scan.last < c.k ∨ left = 0 ∧ c.levels[c.k]! = 0

theorem count (xs : Path) : zeros xs + (bits xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [zeros, bits] at ih ⊢ <;> omega

theorem position (scan : Scan) (c : Cursor) (xs : Path) :
    let out := walk scan c xs
    out.k = c.k + xs.length ∧ out.bit = c.bit + (bits xs).length ∧ out.ends = c.ends := by
  induction xs generalizing c with
  | nil => simp [walk, bits]
  | cons x xs ih =>
    dsimp only
    change (walk scan (step scan c x) xs).k = _ ∧ _
    obtain ⟨k, bit, run⟩ := ih (step scan c x)
    refine ⟨?_, ?_, run.trans (by cases x <;> rfl)⟩
    · cases x <;> simp [step, Cursor.put] at k ⊢ <;> omega
    · change (walk scan (step scan c x) xs).bit = _
      cases x <;> simp [step, Cursor.put, bits] at bit ⊢ <;> omega

theorem read {scan : Scan} {c : Cursor} {xs : Path} {file left}
    (ok : Valid scan c xs) (done : stop scan (walk scan c xs) left)
    (feed : Feeds .jpeg file c.bit (bits xs)) (fuel : Nat) (room : xs.length ≤ fuel) :
    scan.correct file fuel (zeros xs + left) c = .ok (walk scan c xs) := by
  induction ok generalizing fuel with
  | @nil c =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      change scan.last < c.k ∨ left = 0 ∧ c.levels[c.k]! = 0 at done
      rcases done with over | ⟨rfl, empty⟩
      · simp [Scan.correct, over, walk, read_pure]
      · simp [Scan.correct, empty, walk, zeros, read_pure]
  | @empty c xs inside zero _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have rest := ih done feed fuel (by simpa using room)
      have more : zeros xs + 1 + left ≠ 0 := by omega
      rw [zeros, Scan.correct, ite_eq_right (Nat.not_lt_of_ge inside),
        ite_eq_right (by simpa using zero), ite_eq_right more,
        show zeros xs + 1 + left - 1 = zeros xs + left by omega]
      exact rest
  | @known c xs b inside nz _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have h : Feeds .jpeg file c.bit (b :: bits xs) := by simpa [bits] using feed
      obtain ⟨one, after⟩ := h.cons
      change highBit file c.bit = .ok b.toNat at one
      rw [zeros, Scan.correct, ite_eq_right (Nat.not_lt_of_ge inside), ite_eq_left nz,
        one, read_bind]
      exact ih done after fuel (by simpa using room)

/-- info: 'Kotsubu.Spec.Jpeg.Refine.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.Refine.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms position

/-- info: 'Kotsubu.Spec.Jpeg.Refine.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.Refine
