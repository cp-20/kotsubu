import Spec.JpegInitialSlots

/-! # One refinement slot per new JPEG coefficient

The skipped runs and the sign use successive pieces of the same
band. A slot expands to the words of these operations in order.
Between them, the old levels contribute correction bits. -/

namespace Kotsubu.Spec.Jpeg.RefinementSlots
open ACJoined Refine

structure Sign where
  skips : List Path
  path : Path
  positive : Bool
  together : Bool

def ops (x : Sign) : List RefineOp.Op :=
  x.skips.map (fun p => ⟨p, .skip⟩) ++ [⟨x.path, .fresh x.positive x.together⟩]

def size : List RefineOp.Op → Nat
  | [] => 0
  | op :: xs => op.path.length + 1 + size xs

def bytes (x : Sign) :=
  (RefineProgram.inputs (ops x)).map (TokenBuffer.value 2)

def slot (x : Sign) := InitialSlots.pack (!x.together) (bytes x)

theorem following (a b : List RefineOp.Op) :
    RefineProgram.inputs (a ++ b) = RefineProgram.inputs a ++ RefineProgram.inputs b := by
  simp only [RefineProgram.inputs, List.flatMap_append]

theorem consumed (a b : List RefineOp.Op) : size (a ++ b) = size a + size b := by
  induction a with
  | nil => simp [size]
  | cons op a ih => simp only [List.cons_append, size, ih, Nat.add_assoc]

theorem present (x : Sign) : bytes x ≠ [] := by
  simp [bytes, ops, following, RefineProgram.more, RefineOp.words]

theorem written (records : List Nat) (atSlot : Nat) (x : Sign) :
    ACJoined.write records atSlot (slot x) = bytes x :=
  InitialSlots.separate _ (present x) _ _

attribute [local irreducible] TokenBuffer.value

theorem all (records : List Nat) (atSlot : Nat) (xs : List Sign) :
    (expand records atSlot (xs.map slot)).flatten =
      (RefineProgram.inputs (xs.flatMap ops)).map (TokenBuffer.value 2) := by
  induction xs generalizing atSlot with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, expand, List.flatten_cons, written, ih, List.flatMap_cons, following, List.map_append]
    simp only [bytes]

theorem width (xs : List RefineOp.Op) : (RefineProgram.inputs xs).length ≤ size xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons op xs ih =>
    rw [RefineProgram.more, List.length_append, size]
    exact Nat.add_le_add (ACRoom.step op) ih

theorem count (xs : List Sign) : xs.length ≤ size (xs.flatMap ops) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have step : 0 < size (ops x) := by
      rw [ops, consumed, size, size]
      omega
    rw [List.length_cons, List.flatMap_cons, consumed]
    omega

theorem area {scan xs k pending p} (h : ACLayout.Fits scan xs k pending p) :
    k + size p.ops + p.tail.length = scan.last + 1 := by
  induction h with
  | endAt _ endAt _ =>
    exact endAt
  | more _ _ ih =>
    simp only [ACLayout.prepend, size]
    omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.following' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms following

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.consumed' depends on axioms: [propext] -/
#guard_msgs in #print axioms consumed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.present' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms present

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.written' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms written

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.all' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms width

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSlots.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms area

end Kotsubu.Spec.Jpeg.RefinementSlots
