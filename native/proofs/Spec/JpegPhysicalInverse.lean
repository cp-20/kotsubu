import Spec.JpegPhysicalIndex

/-! # Recovering a complete token list from its bytes

The inverse needs only the scan directory and the bytes. Each
lookup returns none for a kind absent from the directory. The
extent in bytes gives the number of reads, so even that count
need not come from a second copy of the list. -/

namespace Kotsubu.Spec.Jpeg.PhysicalInverse
open HeaderNames PhysicalSlot PhysicalIndex

def resolve (s : HeaderNames.Scan) (data : List UInt8) (i : Nat) : Option Input :=
  let word := TokenBuffer.load s.mode (data.drop (i * TokenBuffer.size s.mode))
  let kind := high s.mode word
  let j := (List.range s.n).find? (fun k => s.kind k == kind)
  j.map fun k => ⟨kind, s.value k, low s.mode word⟩

def recover (s : HeaderNames.Scan) (data tail : List UInt8) :=
  (List.range (data.length / TokenBuffer.size s.mode)).map (resolve s (data ++ tail))

variable {s : HeaderNames.Scan} {xs ys : List Input} {t : Input} {i : Nat}

theorem entry (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (tail : List UInt8) (here : xs[i]? = some t) :
    resolve s (TokenBuffer.buffer s.mode xs ++ tail) i = some t := by
  let p := fun k => s.kind k == high s.mode (wordAt s.mode xs tail i)
  change ((List.range s.n).find? p).map (unpack s xs tail i) = some t
  cases found : (List.range s.n).find? p with
  | none =>
    obtain ⟨j, point, _⟩ := PhysicalIndex.unique header fit tail here
    have miss := List.find?_eq_none.mp found j (List.mem_range.mpr point.1)
    exact False.elim (miss (by simp only [p, point.2, beq_self_eq_true]))
  | some j =>
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have kind : s.kind j = high s.mode (wordAt s.mode xs tail i) := by
      simpa only [p, beq_iff_eq] using List.find?_some found
    exact congrArg some (exactInput header fit here (show targets s xs tail i j from ⟨inside, kind⟩)).1

attribute [local irreducible] resolve

theorem all (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (tail : List UInt8) :
    recover s (TokenBuffer.buffer s.mode xs) tail = xs.map some := by
  have pos : 0 < TokenBuffer.size s.mode := by unfold TokenBuffer.size; split <;> decide
  rw [recover, PhysicalSlot.length, Nat.mul_div_cancel _ pos]
  apply List.ext_getElem (by simp)
  intro i _ lt
  simp only [List.getElem_map, List.getElem_range]
  have here := List.getElem?_eq_getElem (by simpa using lt : i < xs.length)
  rw [entry header fit tail here]

theorem uniqueList (first : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (second : SquareBytes.Tables s ys) (also : Events.fits s.mode ys)
    (same : TokenBuffer.buffer s.mode xs = TokenBuffer.buffer s.mode ys) : xs = ys := by
  have eq := all first fit []
  rw [same, all second also] at eq
  have back (ts : List Input) : (ts.map some).filterMap id = ts := by
    induction ts with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.filterMap_cons]; exact congrArg (List.cons _) ih
  rw [← back xs, ← back ys, eq]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalInverse.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalInverse.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalInverse.uniqueList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uniqueList

end Kotsubu.Spec.Jpeg.PhysicalInverse
