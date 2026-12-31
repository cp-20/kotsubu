import Spec.JpegDense
import Spec.JpegEntropy

/-! # Reading the coefficients from JPEG entropy bytes

The little-endian token buffer can have neighboring tokens on
both sides of a sequential square. Finish the pending byte and
stuff FF bytes, then let the format reader remove the stuffing.
There is no list of requested symbols on the reading side. -/

namespace Kotsubu.Spec.Jpeg.SquareBytes
open Writer Coefficient SequentialBlock Dense

/-- Observations about counting, listing and building the tables.
    The coefficient bounds will provide the facts about the tokens. -/
structure Tables (s : HeaderNames.Scan) (xs : List HeaderNames.Input) : Prop where
  counted : Weights.Counted (xs.map HeaderNames.Input.kind) s.count
  room : xs.length < 2 ^ 32
  slots : Kinds.enumerated s.mode s.n s.count s.kind s.value
  tables : Construction.passes s

theorem accounted {s xs} (header : Tables s xs) (fit : Events.fits s.mode xs) :
    Decoded.Account s xs ∧ TokenBuffer.physical s.mode xs := by
  refine ⟨⟨header.counted, header.room, header.slots, header.tables, ?_⟩, ?_⟩
  · intro t ht
    exact ⟨(fit t ht).1, (fit t ht).2.1⟩
  · intro m t ht
    exact (fit t ht).2.2 m

def file (s : HeaderNames.Scan) (xs : List HeaderNames.Input) (b : Writer.Buffer)
    (tail : List UInt8) (back : List Bool) :=
  Entropy.finish (Entropy.send s (TokenBuffer.buffer s.mode xs ++ tail) xs.length b) back

theorem bits {s left xs right} (header : Tables s (left ++ xs ++ right))
    (fit : Events.fits s.mode (left ++ xs ++ right)) (b : Writer.Buffer)
    (clean : b.held.Clean ∧ b.held.size < 8) (tail : List UInt8) (back : List Bool) :
    let start := (b.bits .jpeg).length + (s.stream left).length
    ready s xs ∧ ∃ data, unpack .jpeg (file s (left ++ xs ++ right) b tail back) = .ok data ∧
      Feeds .jpeg data start (s.stream xs) := by
  obtain ⟨record, actual⟩ := accounted header fit
  refine ⟨Coefficient.part record, ?_⟩
  unfold file Entropy.finish
  rw [(Entropy.sent record actual tail b clean).2.2, unpack_pack, BandProgram.emitted,
    BandProgram.emitted]
  refine ⟨_, rfl, ?_⟩
  have feed := (packed_feeds .jpeg ((b.bits .jpeg ++
    ((s.stream left ++ s.stream xs) ++ s.stream right)) ++ back)).append.1.append.2.append.1.append.2
  rw [Nat.zero_add] at feed
  exact feed

def square (p : Part) (data : File) (start : Nat) (previous : Int) :=
  unpack .jpeg data >>= fun raw =>
    (Places.sequential [p]).square p raw previous ⟨start, 0, 0, blank⟩

def words (mode side : Nat) (previous : Int) (q : Nat → Int) :=
  tokens mode side previous (q 0) (collect q 1 63)

theorem read {s : HeaderNames.Scan} {side : Nat} (across down : Nat) {previous : Int}
    {q : Nat → Int} {left right} (seq : s.mode = 3) (small : side < 2)
    (old : range previous) (ok : valid q)
    (header : Tables s (left ++ words s.mode side previous q ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let xs := words s.mode side previous q
    let start := (b.bits .jpeg).length + (s.stream left).length
    square (component s side across down) (file s (left ++ xs ++ right) b tail back) start previous =
      .ok ⟨start + (s.stream xs).length, 0, Sparse.endAt 1 (collect q 1 63), array q⟩ := by
  let p := component s side across down
  have band := allowed p ok 1 63 (by decide) (by decide)
  have layout : words s.mode side previous q =
      tokens s.mode side previous (q 0) (collect q 1 63) := by
    simp only [words]
  have fits : Events.fits s.mode (words s.mode side previous q) := by
    rw [layout]
    exact encoded seq small old ok.1 band
  obtain ⟨known, raw, got, feed⟩ := bits header
    (Events.append (Events.append before fits) after) b clean tail back
  rw [layout] at known feed
  have result := SequentialBlock.read seq small old ok.1 band known feed
  dsimp only at result ⊢
  rw [restored] at result
  unfold square
  rw [got, read_bind]
  simp only [layout, result]

/-- info: 'Kotsubu.Spec.Jpeg.SquareBytes.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accounted

/-- info: 'Kotsubu.Spec.Jpeg.SquareBytes.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.SquareBytes.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.SquareBytes
