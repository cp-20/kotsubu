import Spec.JpegPhysicalWidth

/-! # Each bit of the JPEG scan belongs to one stored word

The ranges use the offsets calculated from the input bytes.
They are half open. Bytes added for stuffing are outside the
unstuffed bit positions used by the reader. -/

namespace Kotsubu.Spec.Jpeg.PhysicalRanges
open PhysicalCursor PhysicalCodes

variable {s : HeaderNames.Scan} {xs : List HeaderNames.Input} {ws : List Nat}
  {w : Writer.Buffer} {tail : List UInt8} {i j b : Nat}

theorem step (h : Given s ws xs) (inside : i < ws.length) :
    cursor s ws w tail i < cursor s ws w tail (i + 1) ∧
    cursor s ws w tail (i + 1) ≤ cursor s ws w tail i + 30 := by
  rw [PhysicalBytes.count h] at inside
  have here := List.getElem?_eq_getElem inside
  have ht := List.mem_of_getElem? here
  have width := PhysicalWidth.bound h ht
  rw [PhysicalCursor.next h here, PhysicalWidth.length h ht]
  omega

theorem ordered (h : Given s ws xs) (ij : i ≤ j) (room : j ≤ ws.length) :
    cursor s ws w tail i ≤ cursor s ws w tail j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases before : i ≤ j
    · exact Nat.le_trans (ih before (by omega)) (Nat.le_of_lt (step h room).1)
    · simp [show i = j + 1 by omega]

def inside (s : HeaderNames.Scan) (ws : List Nat) (w : Writer.Buffer) (tail : List UInt8) (b i : Nat) :=
  i < ws.length ∧ cursor s ws w tail i ≤ b ∧ b < cursor s ws w tail (i + 1)

theorem disjoint (h : Given s ws xs)
    (a : inside s ws w tail b i) (c : inside s ws w tail b j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim ((Nat.not_le.mpr a.2.2) (Nat.le_trans (ordered h lt (Nat.le_of_lt c.1)) c.2.1))
  · exact eq
  · exact False.elim ((Nat.not_le.mpr c.2.2) (Nat.le_trans (ordered h gt (Nat.le_of_lt a.1)) a.2.1))

theorem cover (h : Given s ws xs) (front : (w.bits .jpeg).length ≤ b)
    (back : b < (w.bits .jpeg).length + (s.stream xs).length) (tail : List UInt8) :
    ∃ i, inside s ws w tail b i ∧ ∀ j, inside s ws w tail b j → j = i := by
  have found (n : Nat) (room : n ≤ ws.length) (within : b < cursor s ws w tail n) :
      ∃ i, inside s ws w tail b i := by
    induction n with
    | zero =>
      simp only [cursor, TokenBuffer.consume, List.flatMap_nil, List.length_nil, Nat.add_zero] at within
      omega
    | succ n ih =>
      by_cases before : b < cursor s ws w tail n
      · exact ih (by omega) before
      · exact ⟨n, room, Nat.le_of_not_lt before, within⟩
  rw [← endPos h w tail] at back
  obtain ⟨i, hit⟩ := found ws.length (Nat.le_refl _) back
  exact ⟨i, hit, fun _ other => disjoint h other hit⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalRanges.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalRanges.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalRanges.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms disjoint

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalRanges.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cover

end Kotsubu.Spec.Jpeg.PhysicalRanges
