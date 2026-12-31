import Spec.JpegPhysicalBits

/-! # From a bit of the file back to its unique JPEG token and code

The position counts bits after removing byte stuffing. Classify
it as a prefix bit or a plain bit, and give its actual Boolean value
in the corresponding entry. The directory index and the physical
input word index are both unique. -/

namespace Kotsubu.Spec.Jpeg.PhysicalOwner
open Writer PhysicalCodes PhysicalCursor PhysicalRanges PhysicalFields PhysicalBits

def matchesBit (file : File) (b pos : Nat) (entry : Word) :=
  ∃ v, pos ≤ b ∧ (entry.bits .jpeg)[b - pos]? = some v ∧ valueAt file b = .ok v.toNat

theorem atBit {file b pos} {entry : Word} (seen : has file pos (entry.bits .jpeg))
    (a : pos ≤ b) (z : b < pos + entry.size) : matchesBit file b pos entry := by
  have room : b - pos < (entry.bits .jpeg).length := by rw [bits_length]; omega
  have here := List.getElem?_eq_getElem room
  have eq := seen _ _ here
  rw [Nat.add_sub_of_le a] at eq
  exact ⟨_, a, here, eq⟩

variable {s : HeaderNames.Scan} {ws ns : List Nat} {xs : List HeaderNames.Input}
  {w : Writer.Buffer} {tail : List UInt8} {b i : Nat} {t : HeaderNames.Input}

attribute [local irreducible] matchesBit valueAt PhysicalFields.code plain PhysicalChunks.file cursor

theorem which (h : Given s ws xs) (total : ns.sum = ws.length)
    (clean : w.held.Clean ∧ w.held.size < 8) (here : xs[i]? = some t)
    (hit : inside s ws w tail b i) (back : List Bool) :
    let file := PhysicalChunks.file s ws ns w tail back
    let pos := cursor s ws w tail i
    if b < pos + (code s t).size then matchesBit file b pos (code s t)
    else matchesBit file b (pos + (code s t).size) (plain t) := by
  obtain ⟨first, second⟩ := fields h total here clean tail back
  dsimp only
  split
  next before => exact atBit first hit.2.1 before
  next after =>
    have last := hit.2.2
    rw [prefixEnd h here] at last
    exact atBit second (Nat.le_of_not_lt after) last

attribute [local irreducible] PhysicalValues.points PhysicalValues.unpack issued PhysicalBytes.read

theorem owner (h : Given s ws xs) (total : ns.sum = ws.length) (clean : w.held.Clean ∧ w.held.size < 8)
    (front : (w.bits .jpeg).length ≤ b) (back : b < cursor s ws w tail ws.length) (suffix : List Bool) :
    ∃ i x j, ws[i]? = some x ∧ PhysicalBytes.read s ws tail i = x ∧
      inside s ws w tail b i ∧ (∀ k, inside s ws w tail b k → k = i) ∧
      PhysicalValues.points s x j ∧ (∀ k, PhysicalValues.points s x k → k = j) ∧ issued s x j ∧
      let t := PhysicalValues.unpack s x j
      let file := PhysicalChunks.file s ws ns w tail suffix
      let pos := cursor s ws w tail i
      if b < pos + (code s t).size then matchesBit file b pos (code s t)
      else matchesBit file b (pos + (code s t).size) (plain t) := by
  rw [endPos h] at back
  obtain ⟨i, hit, only⟩ := cover h front back tail
  have here := List.getElem?_eq_getElem hit.1
  obtain ⟨j, points, input, sent, unique⟩ := PhysicalCodes.unique h here
  exact ⟨i, _, j, here, PhysicalBytes.loaded h tail here, hit, only, points, unique, sent,
    which h total clean input hit suffix⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalOwner.atBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atBit

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalOwner.which' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms which

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalOwner.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner

end Kotsubu.Spec.Jpeg.PhysicalOwner
