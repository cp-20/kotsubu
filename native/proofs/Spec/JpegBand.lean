import Spec.JpegBandFollowed
import Spec.JpegPrefix

/-! # A common end in a progressive JPEG scan

The reader may pass a run of blocks before reading another code.
In a later AC scan this only works if the band of each skipped
block contains no level that needs another bit. -/

namespace Kotsubu.Spec.Jpeg.Band
open BandFollowed
open WalkFollowed (cell modify_cell)

variable {s : Scan} {data : File} {m : Memory} {p : Place} {c : Cursor}

theorem wave (first last i : Nat) :
    jpegBandWave {} {} first last i = 1 ↔ first ≤ i ∧ i ≤ last := by
  have one (b : Bool) : b.toNat = 1 ↔ b = true := by cases b <;> decide
  simp only [jpegBandWave, one, Bool.and_eq_true, decide_eq_true_eq]

/-- Bit i is set exactly for nonzero levels in this scan. -/
def Known (s : Scan) (levels : Array Int) (mask : Nat) : Prop :=
  ∀ i < 64, mask.testBit i = true ↔ jpegBandWave {} {} s.first s.last i = 1 ∧ levels[i]! ≠ 0

theorem empty (last : s.last < 64) (none : Known s c.levels 0) {i : Nat}
    (fromPos : s.first ≤ i) (toPos : i ≤ s.last) : c.levels[i]! = 0 := by
  by_cases notZero : c.levels[i]! ≠ 0
  · have h := (none i (by omega)).mpr ⟨(wave _ _ _).mpr ⟨fromPos, toPos⟩, notZero⟩
    simp at h
  · exact Classical.byContradiction notZero

/-- No coefficient in this part of the block needs a correction. -/
theorem through (last : s.last < 64) (none : Known s c.levels 0) (fuel : Nat)
    (first : s.first ≤ c.k) (inside : c.k ≤ s.last + 1) (room : s.last + 1 ≤ c.k + fuel) :
    s.correct data fuel fuel c = .ok { c with k := s.last + 1 } := by
  induction fuel generalizing c with
  | zero =>
    have end' : s.last + 1 = c.k := by omega
    rw [end', Scan.correct]
  | succ fuel ih =>
    by_cases over : s.last < c.k
    · have end' : s.last + 1 = c.k := by omega
      simp [Scan.correct, over, end', pure, Except.pure]
    · have zero := empty (c := c) last none first (Nat.le_of_not_lt over)
      simp only [Scan.correct, over, zero, ne_eq, not_true_eq_false, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      exact ih (c := {c with k := c.k + 1}) none (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- The initial AC scan only needs the count. A refinement scan
also needs an empty band. In either case no codeword is consumed. -/
theorem skip (ac : 0 < s.first) (ordered : s.first ≤ s.last) (last : s.last < 64)
    (start : c.k = s.first) (pending : 0 < c.ends) (quiet : s.high = 0 ∨ Known s c.levels 0)
    (part : Part) (pred : Int) :
    s.square part data pred c = .ok { c with ends := c.ends - 1, k := if s.high = 0 then c.k else s.last + 1 } := by
  have codes (f : Cursor → Read Cursor) : s.codes f 64 c = .ok c := by
    rw [Scan.codes]
    simp only [pending, or_true, ↓reduceIte]
  by_cases high : s.high = 0
  · simp [Scan.square, ac, high, codes, bind, Except.bind, pure, Except.pure]
  · have noBits := through (data := data) (c := c) last (quiet.resolve_left high) 64 (by omega) (by omega) (by omega)
    simp [Scan.square, ac, high, codes, noBits, bind, Except.bind, pure, Except.pure]

def Clear (s : Scan) (squares : Array Squares) (p : Place) : Prop :=
  s.high = 0 ∨ Known s (cell squares p) 0

/-- An unconsumed run keeps all the levels in the grid, including
those above and below the scan. -/
theorem one (ac : 0 < s.first) (ordered : s.first ≤ s.last) (last : s.last < 64)
    (pending : 0 < m.ends) (quiet : Clear s m.squares p) (data : File) :
    ∃ out, s.next data m p = .ok out ∧ out.bit = m.bit ∧ out.ends = m.ends - 1 ∧
      ∀ q, cell out.squares q = cell m.squares q := by
  let cc : Cursor := { bit := m.bit, ends := m.ends, k := s.first, levels := cell m.squares p }
  have pass := skip (c := cc) (data := data) ac ordered last rfl pending quiet s.parts[p.part]! m.before[p.part]!
  unfold Scan.next
  change ∃ out, (s.square _ data _ cc >>= _) = .ok out ∧ _
  rw [pass]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  intro q
  change cell (m.squares.modify p.part (·.put p.x p.y (cell m.squares p))) q = _
  rw [modify_cell]
  split
  · next same => rw [same.1]
  · rfl

theorem run (s : Scan) (data : File) (ac : 0 < s.first) (ordered : s.first ≤ s.last) (last : s.last < 64)
    (ps : List Place) (m : Memory) (count : ps.length ≤ m.ends) (quiet : ∀ p ∈ ps, Clear s m.squares p) :
    ∃ out, ps.foldlM (s.next data) m = .ok out ∧ out.bit = m.bit ∧ out.ends = m.ends - ps.length ∧
      ∀ q, cell out.squares q = cell m.squares q := by
  induction ps generalizing m with
  | nil => exact ⟨m, rfl, rfl, rfl, fun _ => rfl⟩
  | cons p ps ih =>
    rw [List.length_cons] at count
    obtain ⟨mid, step, bit, ends, cells⟩ := one (m := m) ac ordered last (by omega) (quiet p (by simp)) data
    obtain ⟨out, rest, nextBit, left, same⟩ := ih mid (by omega) (by
      intro q member
      unfold Clear
      rw [cells]
      exact quiet q (by simp [member]))
    rw [List.foldlM_cons, step, List.length_cons]
    refine ⟨out, rest, nextBit.trans bit, by omega, fun q => (same q).trans (cells q)⟩

/-- Skip as many blocks as fit in the row. A longer run carries its
remaining count to the next row. -/
theorem row (s : Scan) (data : File) (ac : 0 < s.first) (ordered : s.first ≤ s.last) (last : s.last < 64)
    (ps : List Place) (m : Memory) (small : m.ends < 2 ^ 32)
    (quiet : ∀ p ∈ ps.take (min m.ends ps.length), Clear s m.squares p) :
    let count := jpegBandSkip {} {} m.ends ps.length
    ∃ out, (ps.take count).foldlM (s.next data) m = .ok out ∧ out.bit = m.bit ∧
      out.ends = jpegBandLeft {} {} m.ends count ∧ (∀ q, cell out.squares q = cell m.squares q) ∧
      (out.ends = 0 ∨ count = ps.length) := by
  have used : jpegBandSkip {} {} m.ends ps.length = min m.ends ps.length := by
    unfold jpegBandSkip
    split <;> simp_all only [decide_eq_true_eq] <;> omega
  dsimp only
  rw [used]
  obtain ⟨out, done, bit, left, cells⟩ := run s data ac ordered last _ m
    (by rw [List.length_take]; omega) quiet
  rw [List.length_take] at left
  exact ⟨out, done, bit, by unfold jpegBandLeft; omega, cells, by omega⟩

/-- info: 'Kotsubu.Spec.Jpeg.Band.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip

/-- info: 'Kotsubu.Spec.Jpeg.Band.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.Band.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.Band.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row
end Kotsubu.Spec.Jpeg.Band
