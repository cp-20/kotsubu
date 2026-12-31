import Spec.JpegPhysicalValues

/-! # A left inverse for JPEG words and their kind directory

Scan the directory by the observed high bits. A missing kind
returns none. For a measured stream there is no missing entry
and the inverse recovers the original list without knowing
its field shapes or the Huffman tables. -/

namespace Kotsubu.Spec.Jpeg.PhysicalLookup
open HeaderNames PhysicalValues PhysicalSlot

def find (s : HeaderNames.Scan) (x : Nat) :=
  (List.range s.n).find? (fun j => s.kind j == high s.mode x)

def resolve (s : HeaderNames.Scan) (x : Nat) :=
  (find s x).map (unpack s x)

def recover (s : HeaderNames.Scan) (raw : List Nat) := raw.map (resolve s)

variable {s : HeaderNames.Scan} {raw : List Nat} {xs ys : List Input}
  {i x j : Nat}

theorem found (p : Indexed s raw xs) (atI : raw[i]? = some x) :
    find s x = some j ↔ points s x j := by
  unfold find
  constructor
  · intro lookup
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some lookup),
      by simpa only [beq_iff_eq] using List.find?_some lookup⟩
  · intro hit
    obtain ⟨k, _, _, only⟩ := PhysicalValues.unique p atI
    cases lookup : (List.range s.n).find? (fun j => s.kind j == high s.mode x) with
    | none =>
      have miss := List.find?_eq_none.mp lookup j (List.mem_range.mpr hit.1)
      exact False.elim (miss (by simp [hit.2]))
    | some n =>
      have inside := List.mem_range.mp (List.mem_of_find?_eq_some lookup)
      have kind : s.kind n = high s.mode x := by
        simpa only [beq_iff_eq] using List.find?_some lookup
      rw [only n ⟨inside, kind⟩, only j hit]

attribute [local irreducible] find unpack

theorem atWord (p : Indexed s raw xs) (atI : raw[i]? = some x) :
    resolve s x = xs[i]? := by
  obtain ⟨j, hit, exactAt, _⟩ := PhysicalValues.unique p atI
  rw [resolve, (found p atI).mpr hit, exactAt, Option.map_some]

theorem all (p : Indexed s raw xs) : recover s raw = xs.map some := by
  rw [recover, p.same, List.map_map]
  apply List.map_congr_left
  intro t member
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp member
  exact (atWord p (word p here)).trans here

theorem unique (first : Indexed s raw xs) (second : Indexed s raw ys) : xs = ys := by
  have undo (ts : List Input) : (ts.map some).filterMap id = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.filterMap_cons]
      exact congrArg (List.cons t) ih
  rw [← undo xs, ← undo ys, ← all first, ← all second]

theorem equal (p : Indexed s raw xs) {a b : Input} {k : Nat}
    (left : xs[i]? = some a) (right : xs[k]? = some b) :
    raw[i]? = raw[k]? ↔ a = b := by
  constructor
  · intro same
    have there := word p left
    rw [same] at there
    exact Option.some.inj (left.symm.trans ((atWord p (word p left)).symm.trans
      ((atWord p there).trans right)))
  · intro eq
    rw [word p left, word p right, eq]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalLookup.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalLookup.atWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atWord

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalLookup.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalLookup.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalLookup.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equal

end Kotsubu.Spec.Jpeg.PhysicalLookup
