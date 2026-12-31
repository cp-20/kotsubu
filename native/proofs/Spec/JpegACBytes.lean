import Spec.JpegACTarget

/-! # Read back a complete AC refinement square from its packed words

A legal later AC scan fixes the band and precision. Derive the
whole list of words from the signed target levels. A surrounding
prefix and suffix can have their own tokens, and the first byte
need not start at this square. The low bit completes the array. -/

namespace Kotsubu.Spec.Jpeg.ACBytes
open Writer ACSource ACTarget

def later (scan : Scan) := band scan ∧ 0 < scan.first ∧ scan.high = scan.low + 1 ∧ scan.progressive = true

def read (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (bit : Nat)
    (previous : Int) (data : File) :=
  unpack .jpeg data >>= fun raw =>
    scan.square (SequentialBlock.component s 0 1 1) raw previous (initial scan q bit)

theorem square {s : HeaderNames.Scan} {scan blocks left right} (q : Nat → Int)
    (mode : s.mode = 2) (ac : later scan) (count : 0 < blocks ∧ blocks ≤ 32767)
    (header : SquareBytes.Tables s (left ++ inputs s.mode scan q blocks ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (previous : Int) (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let bit := (b.bits .jpeg).length + (s.stream left).length
    read s scan q bit previous
      (SquareBytes.file s (left ++ inputs s.mode scan q blocks ++ right) b tail back) =
      .ok (expected s scan q blocks bit) := by
  obtain ⟨order, first, high, prog⟩ := ac
  let bit := (b.bits .jpeg).length + (s.stream left).length
  have ok := (valid s q bit order count).1
  have got := LaterBand.bytes ok mode first (by omega) order.2.1 prog previous header
    before after b clean rfl tail back
  rw [restored s q bit order count] at got
  unfold bit at got
  simp only [read, inputs, got]

theorem levels {s : HeaderNames.Scan} {scan blocks left right} (q : Nat → Int)
    (mode : s.mode = 2) (ac : later scan) (count : 0 < blocks ∧ blocks ≤ 32767)
    (header : SquareBytes.Tables s (left ++ inputs s.mode scan q blocks ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (previous : Int) (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) (low : scan.low = 0) :
    let bit := (b.bits .jpeg).length + (s.stream left).length
    (read s scan q bit previous
      (SquareBytes.file s (left ++ inputs s.mode scan q blocks ++ right) b tail back) >>= fun out =>
        pure out.levels) = .ok (Dense.array q) := by
  have got := square q mode ac count header before after previous b clean tail back
  dsimp only at got ⊢
  rw [got, read_bind, read_pure, ACTarget.last low]

/-- info: 'Kotsubu.Spec.Jpeg.ACBytes.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

/-- info: 'Kotsubu.Spec.Jpeg.ACBytes.levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levels

end Kotsubu.Spec.Jpeg.ACBytes
