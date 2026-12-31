import Spec.JpegPhysicalSlice

/-! # Looking up an individual stored token in the final JPEG file

The little-endian input offset, unique directory row and the
readable bit interval describe the same symbol and payload. The
one-action schedule is obtained from the shape of that row. -/

namespace Kotsubu.Spec.Jpeg.PhysicalAt
open PhysicalCodes PhysicalValues

variable {s : HeaderNames.Scan} {ws ns : List Nat} {xs : List HeaderNames.Input}
  {i x j : Nat} {t : HeaderNames.Input} {w : Writer.Buffer}

theorem cut (here : xs[i]? = some t) :
    xs.take i ++ [t] ++ xs.drop (i + 1) = xs := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  rw [← List.take_succ_eq_append_getElem inside, List.take_append_drop]

def start (s : HeaderNames.Scan) (w : Writer.Buffer) (xs : List HeaderNames.Input) (i : Nat) :=
  (w.bits .jpeg).length + (s.stream (xs.take i)).length

def reads (s : HeaderNames.Scan) (file : File) (pos : Nat) (t : HeaderNames.Input) :=
  ∃ n, Fields.Shape s.mode t.kind t.meaning n ∧
    Entropy.receive s file pos [Schedule.action (s.item t) n] =
      .ok ([Issued.request (s.item t)], pos + (s.stream [t]).length)

attribute [local irreducible] Entropy.receive HeaderNames.Scan.stream Schedule.action
  Issued.request PhysicalChunks.file PhysicalValues.unpack

theorem one (h : Given s ws xs) (total : ns.sum = ws.length) (here : xs[i]? = some t)
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    reads s (PhysicalChunks.file s ws ns w tail back) (start s w xs i) t := by
  obtain ⟨n, shape⟩ := ((accounted h).1.input t (List.mem_of_getElem? here)).2
  have use : Schedule.Plan s [t] [Schedule.action (s.item t) n] := .cons shape .nil
  have part : Given s ws (xs.take i ++ [t] ++ xs.drop (i + 1)) := by rwa [cut here]
  exact ⟨n, shape, PhysicalSlice.receive part total use clean tail back⟩

attribute [local irreducible] reads start issued points PhysicalBytes.read

theorem fromBytes (h : Given s ws xs) (total : ns.sum = ws.length) (here : ws[i]? = some x)
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    PhysicalBytes.read s ws tail i = x ∧ ∃ j, points s x j ∧ issued s x j ∧
      reads s (PhysicalChunks.file s ws ns w tail back) (start s w xs i) (unpack s x j) ∧
      ∀ k, points s x k → k = j := by
  obtain ⟨j, hit, input, code, only⟩ := PhysicalCodes.unique h here
  exact ⟨PhysicalBytes.loaded h tail here, j, hit, code, one h total input clean tail back, only⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalAt.cut' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms cut

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalAt.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalAt.fromBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromBytes

end Kotsubu.Spec.Jpeg.PhysicalAt
