import Spec.JpegRefinementInterval
import Spec.JpegPhysicalWords
import Spec.JpegACBytes

/-! # Reading a square with a separately emitted refinement tail

The sign slots depend only on the levels and the band. The
chosen slot offset, the other end records, the byte suffix and
the bits following the scan are arbitrary. The result uses the
bit length of these very words, including the explicit end. -/

namespace Kotsubu.Spec.Jpeg.RefinementBytes
open LaterBand RefinementInterval RefinementEnd RefinementSlots

variable {s : HeaderNames.Scan} {scan : Scan} {blocks : Nat} {b : Bits} {q : Nat → Int}
  {left right : List HeaderNames.Input}

def recovers (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (blocks : Nat)
    (left right : List HeaderNames.Input) (raw : List Nat) :=
  let xs := words s.mode (layout scan q blocks)
  (∀ i x, raw[i]? = some x → PhysicalWords.atWord s (left ++ xs ++ right) (left.length + i) x) ∧
  ∀ (previous : Int) (out : Writer.Buffer), out.held.Clean ∧ out.held.size < 8 →
    ∀ tail back,
      let bit := (out.bits .jpeg).length + (s.stream left).length
      let data := ACFinish.file s left right raw out tail back
      ACBytes.read s scan q bit previous data = .ok (expected s scan q blocks bit)

attribute [local irreducible] ACBytes.read ACFinish.file SquareBytes.file RefinementEnd.expected

theorem read {raw : List Nat}
    (mode : s.mode = 2) (ac : ACBytes.later scan) (run : 0 < blocks ∧ blocks ≤ 32767)
    (header : SquareBytes.Tables s (left ++ words s.mode (layout scan q blocks) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (same : (words 2 (layout scan q blocks)).map (TokenBuffer.value 2) = raw) :
    recovers s scan q blocks left right raw := by
  obtain ⟨order, first, high, prog⟩ := ac
  have seen : (words s.mode (layout scan q blocks)).map (TokenBuffer.value s.mode) = raw := by
    rw [mode, same]
  have fit := encoded (valid s q 0 order run).1 mode
  have all := Events.append (Events.append before fit) after
  refine ⟨fun i x h => ((PhysicalWords.all header all seen).2 i x h).2, ?_⟩
  intro previous out clean tail back
  let bit := (out.bits .jpeg).length + (s.stream left).length
  have ok := (valid s q bit order run).1
  have got := LaterBand.bytes ok mode first (by omega) order.2.1 prog previous header
    before after out clean rfl tail back
  rw [RefinementEnd.square s q bit order run] at got
  have hit : ACBytes.read s scan q bit previous
      (SquareBytes.file s (left ++ words s.mode (layout scan q blocks) ++ right) out tail back) =
      .ok (expected s scan q blocks bit) := by
    unfold ACBytes.read
    exact got
  dsimp only
  rw [ACFinish.same seen left right out tail back, hit]

attribute [local irreducible] recovers interval

theorem square (mode : s.mode = 2) (ac : ACBytes.later scan)
    (run : 0 < blocks ∧ blocks ≤ 32767) (seen : stored b (ACTarget.layout scan q blocks).tail)
    (header : SquareBytes.Tables s (left ++ words s.mode (layout scan q blocks) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right) :
    let n := RefinementOrder.count (ACSource.cells scan q) scan.first (scan.last + 1 - scan.first)
    ∃ ys : List Sign, ys.length = n ∧ (∀ y ∈ ys, RefinementOrder.compact y) ∧
      ∀ records atSlot, recovers s scan q blocks left right
        (interval records atSlot ys blocks b (ACTarget.layout scan q blocks).tail) := by
  obtain ⟨ys, size, tight, forAll⟩ := fromLevels scan q run seen
  refine ⟨ys, size, tight, ?_⟩
  intro records atSlot
  apply read mode ac run header before after
  rw [forAll records atSlot]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementBytes.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBytes.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementBytes
