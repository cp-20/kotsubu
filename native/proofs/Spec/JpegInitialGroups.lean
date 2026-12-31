import Spec.JpegInitialBytes
import Spec.JpegPhysicalLookup

/-! # Counting the actual words of an initial JPEG AC scan

One group consists of a square, the following squares covered
by its end run and the physical words for that interval. A
square reaching the last position owns no end word. The other
groups can have either one or two words for the run. -/

namespace Kotsubu.Spec.Jpeg.InitialGroups
open FirstBand InitialBytes

structure Group where
  levels : Sparse.Levels
  blocks : Nat
  stored : List (List Nat)
  suffix : List Nat

def raw (g : Group) := g.stored.flatten ++ g.suffix

def fields (s : HeaderNames.Scan) (scan : Scan) (g : Group) :=
  FirstBand.words s.mode g.blocks scan (InitialWords.levels scan.low g.levels)

def checked (scan : Scan) (g : Group) :=
  InitialRead.eligible scan scan.first g.levels ∧
  InitialWords.Sequence scan.low scan.first g.levels g.stored ∧
  ends scan g.levels g.blocks g.suffix

structure Seen (scan : Scan) (gs : List Group) : Prop where
  first : Initial scan
  depth : 8 ≤ scan.bits
  groups : ∀ g ∈ gs, checked scan g

variable {s : HeaderNames.Scan} {scan : Scan} {g : Group} {gs : List Group}

theorem group (mode : s.mode = 1) (first : Initial scan) (depth : 8 ≤ scan.bits)
    (h : checked scan g) :
    Events.fits s.mode (fields s scan g) ∧ raw g = (fields s scan g).map (TokenBuffer.value s.mode) := by
  obtain ⟨pos, small⟩ := run h.2.2
  refine ⟨encoded mode first (InitialRead.allowed depth h.1) pos small, ?_⟩
  rw [fields, mode]
  exact (InitialBytes.stored h.2.1 h.2.2).symm

attribute [local irreducible] raw fields Events.fits TokenBuffer.value

theorem all (mode : s.mode = 1) (h : Seen scan gs) :
    Events.fits s.mode (gs.flatMap (fields s scan)) ∧
    gs.flatMap raw = (gs.flatMap (fields s scan)).map (TokenBuffer.value s.mode) := by
  induction gs with
  | nil => simp [Events.fits]
  | cons g gs ih =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp h.groups
    obtain ⟨head, before⟩ := group mode h.first h.depth here
    obtain ⟨rest, after⟩ := ih ⟨h.first, h.depth, later⟩
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, before, after]
    exact ⟨Events.append head rest, rfl⟩

theorem directory (mode : s.mode = 1) (h : Seen scan gs)
    (counts : PhysicalCounts.Measured s (gs.flatMap raw)) :
    PhysicalValues.Indexed s (gs.flatMap raw) (gs.flatMap (fields s scan)) :=
  ⟨counts, (all mode h).1, (all mode h).2⟩

theorem inverse (mode : s.mode = 1) (h : Seen scan gs)
    (counts : PhysicalCounts.Measured s (gs.flatMap raw)) :
    PhysicalLookup.recover s (gs.flatMap raw) = (gs.flatMap (fields s scan)).map some :=
  PhysicalLookup.all (directory mode h counts)
/-- info: 'Kotsubu.Spec.Jpeg.InitialGroups.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms group

/-- info: 'Kotsubu.Spec.Jpeg.InitialGroups.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.InitialGroups.directory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms directory

/-- info: 'Kotsubu.Spec.Jpeg.InitialGroups.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inverse

end Kotsubu.Spec.Jpeg.InitialGroups
