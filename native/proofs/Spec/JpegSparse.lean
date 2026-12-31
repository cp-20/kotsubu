import Spec.JpegGaps

/-! # Reading a sparse list of AC levels

The writer visits nonzero levels in order of their absolute band
positions. Their gaps can contain arbitrarily many whole zero runs.
After the last level the reader can still have a tail to read. -/

namespace Kotsubu.Spec.Jpeg.Sparse
open Writer BandStep BandProgram Gaps

abbrev Levels := List (Nat × Int)

def code : Nat → Levels → List Op
  | _, [] => []
  | k, (i, v) :: rest => coding (i - k) v ++ code (i + 1) rest

def endAt : Nat → Levels → Nat
  | k, [] => k
  | _, (i, _) :: rest => endAt (i + 1) rest

def write (scan : Scan) : Array Int → Levels → Array Int
  | a, [] => a
  | a, (i, v) :: rest => write scan (a.setIfInBounds i (v * 2 ^ scan.low)) rest

def allows (scan : Scan) : Nat → Levels → Prop
  | _, [] => True
  | k, (i, v) :: rest => k ≤ i ∧ i ≤ scan.last ∧ v ≠ 0 ∧ v.natAbs < 1024 ∧
      Signed.width v + scan.low ≤ scan.bits + 2 ∧ allows scan (i + 1) rest

theorem join (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (a b : List Op) :
    play s scan side c (a ++ b) = play s scan side (play s scan side c a) b := by
  simp only [play, List.foldl_append]

theorem chain {s : HeaderNames.Scan} {scan : Scan} {side : Nat} {c : Cursor} {a b : List Op}
    (h : precedes s scan side c a)
    (t : precedes s scan side (play s scan side c a) b) :
    precedes s scan side c (a ++ b) := by
  intro tail rest
  rw [join] at rest
  rw [List.append_assoc]
  exact h _ (t _ rest)

theorem written (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (xs : Levels)
    (live : c.ends = 0) (ok : allows scan c.k xs) :
    let after := play s scan side c (code c.k xs)
    after.k = endAt c.k xs ∧ after.levels = write scan c.levels xs ∧
      after.ends = 0 ∧ precedes s scan side c (code c.k xs) := by
  induction xs generalizing c with
  | nil =>
    simp [play, code, endAt, write, live, precedes]
  | cons iv rest ih =>
    obtain ⟨i, v⟩ := iv
    obtain ⟨lo, hi, nz, bound, width, tail⟩ := ok
    have pos : c.k + (i - c.k) = i := by omega
    let next := play s scan side c (coding (i - c.k) v)
    obtain ⟨k, levels, active, before⟩ :=
      level s scan side (i - c.k) v c live (by omega) nz bound width
    rw [pos] at k levels
    change next.k = i + 1 at k
    change next.levels = _ at levels
    rw [← k] at tail
    have step := ih next active tail
    dsimp only at step ⊢
    rw [k, levels] at step
    rw [code, join, write, endAt]
    exact ⟨step.1, step.2.1, step.2.2.1, chain before step.2.2.2⟩

/-- info: 'Kotsubu.Spec.Jpeg.Sparse.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join

/-- info: 'Kotsubu.Spec.Jpeg.Sparse.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chain

/-- info: 'Kotsubu.Spec.Jpeg.Sparse.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

end Kotsubu.Spec.Jpeg.Sparse
