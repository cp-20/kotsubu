import Spec.PieceList
import Spec.Strip

/-! # Dimensions reported with a file

After a PNG or WebP read, both the original and the fitted sizes are
in display order. The header words written in finish() describe them
even if the output file has been split into many pieces. -/

namespace Kotsubu.Spec.Output

variable {α : Type} [Inhabited α]

/-- The six words after status. These are in the order of the C
    declaration, independently of the JavaScript destructuring. -/
structure Describes (h : Heap) (i : Nat) (source fitted : Grid α) (o frames general : Nat) : Prop where
  w : h.word (i + 1) = Strip.width fitted.w fitted.h o
  hgt : h.word (i + 2) = Strip.height fitted.w fitted.h o
  fullW : h.word (i + 3) = Strip.width source.w source.h o
  fullH : h.word (i + 4) = Strip.height source.w source.h o
  count : h.word (i + 5) = frames
  path : h.word (i + 6) = general

/-- The dimensions of both displayed pictures travel with the exact
    bytes of the file. The source and the fitted grid can differ. -/
theorem reported {h : Heap} {i o frames general fuel : Nat} {ps : List Piece}
    {source fitted : Grid α} (lo : 1 ≤ o) (hi : o ≤ 8)
    (sourceSize : 0 < source.w ∧ 0 < source.h) (outputSize : 0 < fitted.w ∧ 0 < fitted.h)
    (header : Describes h i source fitted o frames general)
    (ready : Ready h i ps) (enough : ps.length < fuel) :
    report h (4 * i) = ⟨(turned o fitted).w, (turned o fitted).h,
      (turned o source).w, (turned o source).h, frames, general != 0⟩ ∧
    result h (4 * i) fuel = some ⟨0, (file ps).length, file ps⟩ := by
  have full := Strip.placed source lo hi sourceSize.1 sourceSize.2
  have done := Strip.placed fitted lo hi outputSize.1 outputSize.2
  refine ⟨?_, delivered ready enough⟩
  simp only [report, Nat.mul_div_cancel_left _ (by decide : 0 < 4), full.1, full.2.1, done.1,
    done.2.1, header.w, header.hgt, header.fullW, header.fullH, header.count, header.path]

/-- info: 'Kotsubu.Spec.Output.reported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reported

end Kotsubu.Spec.Output
