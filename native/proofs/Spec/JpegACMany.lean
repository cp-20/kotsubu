import Spec.JpegACClose

/-! # One correction string for a run of JPEG blocks

The first cursor can already be part way through its band.
Each later block supplies fresh levels. Only the position in
the scan and the remaining count carry over to the next block. -/

namespace Kotsubu.Spec.Jpeg.ACMany
open Writer Refine

structure Block where
  first : Nat
  levels : Array Int
  path : Path

def beginAt (b : Block) (i n : Nat) : Cursor := ⟨i, n, b.first, b.levels⟩

def valid (scan : Scan) (b : Block) :=
  Valid scan (beginAt b 0 0) b.path ∧ b.first + b.path.length = scan.last + 1

def updated (scan : Scan) (b : Block) := (walk scan (beginAt b 0 0) b.path).levels

def corrections (bs : List Block) := bs.flatMap fun b => bits b.path

abbrev Result := List (Array Int) × Nat × Nat

def read (scan : Scan) (p : Part) (file : File) : List Block → Nat → Nat → Read Result
  | [], i, n => .ok ([], i, n)
  | b :: bs, i, n => do
    let got ← scan.square p file 0 (beginAt b i n)
    let rest ← read scan p file bs got.bit got.ends
    return (got.levels :: rest.1, rest.2)

theorem ready {scan b} (h : valid scan b) (i n : Nat) :
    Valid scan (beginAt b i n) b.path ∧
      (walk scan (beginAt b i n) b.path).k = scan.last + 1 ∧
      (walk scan (beginAt b i n) b.path).levels = updated scan b := by
  have pos := (position scan (beginAt b i n) b.path).1
  refine ⟨ACClose.validCount (WalkBits.same h.1 i) n, pos.trans h.2, ?_⟩
  change (walk scan { WalkBits.atBit (beginAt b 0 0) i with ends := n } b.path).levels = _
  rw [ACClose.levels, WalkBits.shift]
  rfl

theorem square {scan : Scan} (ac : 0 < scan.first) (later : scan.high ≠ 0)
    (p : Part) (file : File) (c : Cursor) :
    scan.square p file 0 c = RefineClose.read scan p file 64 c := by
  simp only [Scan.square, ite_eq_left ac, ite_eq_right later, read_pure, read_bind]
  rfl

theorem one {scan : Scan} {file b i n}
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64) (p : Part)
    (h : valid scan b) (has : 0 < n) (feed : Feeds .jpeg file i (bits b.path)) :
    scan.square p file 0 (beginAt b i n) =
      .ok ⟨i + (bits b.path).length, n - 1, scan.last + 1, updated scan b⟩ := by
  obtain ⟨ok, endHere, values⟩ := ready h i n
  rw [square ac later, RefineClose.covered (c := beginAt b i n) p small has ok endHere feed, values]
  rfl

theorem many {scan : Scan} {file i n} {bs : List Block}
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64) (p : Part)
    (ok : ∀ b ∈ bs, valid scan b) (enough : List.length bs ≤ n)
    (feed : Feeds .jpeg file i (corrections bs)) :
    read scan p file bs i n =
      .ok (bs.map (updated scan), i + (corrections bs).length, n - bs.length) := by
  induction bs generalizing i n with
  | nil => simp [read, corrections]
  | cons b bs ih =>
    rw [List.length_cons] at enough
    have split : corrections (b :: bs) = bits b.path ++ corrections bs := by simp [corrections]
    rw [split] at feed
    obtain ⟨first, next⟩ := feed.append
    have following := ih (fun x hx => ok x (by simp [hx])) (n := n - 1) (by omega) next
    rw [read, one ac later small p (ok b (by simp)) (by omega) first, read_bind, following, read_bind,
      read_pure, split, List.length_append, List.map_cons, List.length_cons, Nat.add_assoc]
    have remaining : n - 1 - bs.length = n - (bs.length + 1) := by omega
    rw [remaining]
/-- info: 'Kotsubu.Spec.Jpeg.ACMany.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

/-- info: 'Kotsubu.Spec.Jpeg.ACMany.square' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms square

/-- info: 'Kotsubu.Spec.Jpeg.ACMany.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.ACMany.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms many

end Kotsubu.Spec.Jpeg.ACMany
