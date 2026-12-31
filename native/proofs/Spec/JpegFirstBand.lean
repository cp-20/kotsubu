import Spec.JpegSquareBytes

/-! # The progressive scan that first gives a band of AC levels

Each nonzero carries its absolute position and its signed value
before shifting. A common end applies to the current square too.
A square already covered by the run consumes no bit at all. -/

namespace Kotsubu.Spec.Jpeg.FirstBand
open Writer Coefficient SequentialBlock Sparse

structure Initial (scan : Scan) : Prop where
  ac : 0 < scan.first
  ordered : scan.first ≤ scan.last
  bound : scan.last < 64
  first : scan.high = 0
  progressive : scan.progressive = true

def words (mode blocks : Nat) (scan : Scan) (xs : Levels) :=
  Trailing.tokens mode 0 blocks scan.last scan.first xs

def remaining (scan : Scan) (xs : Levels) (blocks : Nat) :=
  if endAt scan.first xs ≤ scan.last then blocks - 1 else 0

theorem encoded {s : HeaderNames.Scan} {scan : Scan} {blocks xs}
    (mode : s.mode = 1) (first : Initial scan) (ok : allows scan scan.first xs)
    (pos : 0 < blocks) (bound : blocks ≤ 32767) :
    Events.fits s.mode (words s.mode blocks scan xs) :=
  Trailing.encoded (s := s) (scan := scan) (side := 0) (c := ⟨0, 0, scan.first, blank⟩)
    (.inl ⟨mode, rfl, first.progressive⟩) (.inr ⟨mode, pos, bound⟩) rfl ok

theorem read {s : HeaderNames.Scan} {scan : Scan} {blocks xs file start}
    (a : Array Int) (previous : Int) (mode : s.mode = 1) (first : Initial scan)
    (ok : allows scan scan.first xs) (pos : 0 < blocks) (bound : blocks ≤ 32767)
    (known : ready s (words s.mode blocks scan xs))
    (feed : Feeds .jpeg file start (s.stream (words s.mode blocks scan xs))) :
    scan.square (component s 0 1 1) file previous ⟨start, 0, scan.first, a⟩ =
      .ok ⟨start + (s.stream (words s.mode blocks scan xs)).length, remaining scan xs blocks,
        endAt scan.first xs, write scan a xs⟩ := by
  let c : Cursor := ⟨start, 0, scan.first, a⟩
  have ac := Trailing.read (s := s) (c := c) (scan := scan) (side := 0)
    (.inl ⟨mode, rfl, first.progressive⟩) (.inr ⟨mode, pos, bound⟩) rfl ok first.bound known feed
  change scan.codes (scan.firstAc (component s 0 1 1).ac file) 64 c =
    .ok ⟨start + (s.stream (words s.mode blocks scan xs)).length,
      if endAt scan.first xs ≤ scan.last then blocks else 0, endAt scan.first xs, write scan a xs⟩ at ac
  have left : (if endAt scan.first xs ≤ scan.last then blocks else 0) - 1 =
      remaining scan xs blocks := by unfold remaining; split <;> rfl
  change scan.square _ _ _ c = _
  simp only [Scan.square, ite_eq_left first.ac, ite_eq_left first.first, read_pure,
    read_bind, ac, left]

theorem carried {scan : Scan} (first : Initial scan) (p : Part) (raw : File) (previous : Int)
    (start left : Nat) (a : Array Int) :
    scan.square p raw previous ⟨start, left + 1, scan.first, a⟩ =
      .ok ⟨start, left, scan.first, a⟩ := by
  let c : Cursor := ⟨start, left + 1, scan.first, a⟩
  have over : scan.codes (scan.firstAc p.ac raw) 64 c = .ok c := by
    rw [Scan.codes, ite_eq_left (.inr (Nat.zero_lt_succ left))]
  change scan.square p raw previous c = _
  simp only [Scan.square, ite_eq_left first.ac, ite_eq_left first.first, read_pure, read_bind, over]
  rfl

theorem bytes {s : HeaderNames.Scan} {scan : Scan} {blocks xs left right}
    (a : Array Int) (previous : Int) (mode : s.mode = 1) (first : Initial scan)
    (ok : allows scan scan.first xs) (pos : 0 < blocks) (bound : blocks ≤ 32767)
    (header : SquareBytes.Tables s (left ++ words s.mode blocks scan xs ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let part := words s.mode blocks scan xs
    let i := (b.bits .jpeg).length + (s.stream left).length
    (unpack .jpeg (SquareBytes.file s (left ++ part ++ right) b tail back) >>= fun raw =>
      scan.square (component s 0 1 1) raw previous ⟨i, 0, scan.first, a⟩) =
        .ok ⟨i + (s.stream part).length, remaining scan xs blocks, endAt scan.first xs,
          write scan a xs⟩ := by
  have fit := encoded mode first ok pos bound
  obtain ⟨known, raw, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before fit) after) b clean tail back
  dsimp only
  rw [got, read_bind]
  exact read a previous mode first ok pos bound known feed

/-- info: 'Kotsubu.Spec.Jpeg.FirstBand.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.FirstBand.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.FirstBand.carried' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms carried

/-- info: 'Kotsubu.Spec.Jpeg.FirstBand.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

end Kotsubu.Spec.Jpeg.FirstBand
