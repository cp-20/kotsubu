import Spec.JpegRefineClose

/-! # A complete AC refinement square

Advance past all new levels and full zero runs. An end already
in force does not take a code. Either kind of end leaves old
coefficients to correct. Decode the whole square directly from
the bytes of its entropy segment. -/

namespace Kotsubu.Spec.Jpeg.LaterBand
open Writer Coefficient RefineProgram

structure Plan where
  ops : List RefineOp.Op
  endKind : RefineEnd.Kind
  tail : Refine.Path

def words (mode : Nat) (p : Plan) :=
  inputs p.ops ++ RefineEnd.words mode p.endKind (Refine.bits p.tail)

def allowed (s : HeaderNames.Scan) (scan : Scan) (c : Cursor) (p : Plan) :=
  c.k ≤ scan.last + 1 ∧ (c.ends = 0 ∨ p.ops = []) ∧ Valid s scan c p.ops ∧
    RefineClose.valid scan (play s scan c p.ops) p.endKind p.tail

def result (s : HeaderNames.Scan) (scan : Scan) (c : Cursor) (p : Plan) :=
  RefineClose.result scan (play s scan c p.ops) p.endKind p.tail
    (c.bit + (s.stream (words s.mode p)).length)

theorem encoded {s scan c p} (ok : allowed s scan c p) (mode : s.mode = 2) :
    Events.fits s.mode (words s.mode p) := by
  rw [mode]
  exact Events.append (RefineProgram.encoded ok.2.2.1) (RefineEnd.encoded ok.2.2.2.1)

theorem square {s scan c p file} (ok : allowed s scan c p)
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64)
    (prog : scan.progressive = true) (previous : Int) (known : ready s (words s.mode p))
    (feed : Feeds .jpeg file c.bit (s.stream (words s.mode p))) :
    scan.square (SequentialBlock.component s 0 1 1) file previous c = .ok (result s scan c p) := by
  obtain ⟨inside, active, valid, final⟩ := ok
  obtain ⟨low, bound, _, bits⟩ := limits valid inside
  unfold words at known feed
  have head : ready s (inputs p.ops) := fun t ht => known t (List.mem_append.mpr (.inl ht))
  have tail : ready s (RefineEnd.words s.mode p.endKind (Refine.bits p.tail)) :=
    fun t ht => known t (List.mem_append.mpr (.inr ht))
  rw [BandProgram.emitted] at feed
  obtain ⟨first, rest⟩ := feed.append
  rw [← bits] at rest
  have pre : scan.codes (scan.laterAc (book s 2) file) 64 c =
      scan.codes (scan.laterAc (book s 2) file) (64 - p.ops.length) (play s scan c p.ops) := by
    rcases active with live | empty
    · exact block valid live small head first
    · rw [empty]; rfl
  have endRead := RefineClose.finish prog small final (64 - p.ops.length) (by omega) tail rest
  unfold result
  rw [words, BandProgram.emitted, List.length_append, ← Nat.add_assoc, ← bits]
  simp only [Scan.square, ite_eq_left ac, ite_eq_right later, read_pure, read_bind]
  change RefineClose.read scan (SequentialBlock.component s 0 1 1) file 64 c = _
  unfold RefineClose.read at endRead ⊢
  change scan.codes (scan.laterAc (SequentialBlock.component s 0 1 1).ac file) 64 c = _ at pre
  rw [pre]
  exact endRead

theorem bytes {s scan c p left right} (ok : allowed s scan c p) (mode : s.mode = 2)
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64)
    (prog : scan.progressive = true) (previous : Int)
    (header : SquareBytes.Tables s (left ++ words s.mode p ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (start : c.bit = (b.bits .jpeg).length + (s.stream left).length)
    (tail : List UInt8) (back : List Bool) :
    (unpack .jpeg (SquareBytes.file s (left ++ words s.mode p ++ right) b tail back) >>= fun raw =>
      scan.square (SequentialBlock.component s 0 1 1) raw previous c) = .ok (result s scan c p) := by
  obtain ⟨known, raw, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before (encoded ok mode)) after) b clean tail back
  rw [← start] at feed
  rw [got, read_bind]
  exact square ok ac later small prog previous known feed

/-- info: 'Kotsubu.Spec.Jpeg.LaterBand.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.LaterBand.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

/-- info: 'Kotsubu.Spec.Jpeg.LaterBand.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

end Kotsubu.Spec.Jpeg.LaterBand
