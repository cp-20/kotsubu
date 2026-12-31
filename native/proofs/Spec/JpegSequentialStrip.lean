import Spec.JpegSequentialOrder
import Spec.JpegSequentialPredict

/-! # One order for the packed JPEG row and the interleaved scan

A strip in the writer is indexed by MCU row, then by block
number in that strip. The reader instead identifies every square
by its component and its coordinates within that plane. Match
both orders before computing any predictor differences. -/

namespace Kotsubu.Spec.Jpeg.SequentialStrip
open WalkFollowed SequentialOrder SequentialPredict

structure Source where
  levels : Nat → Nat → Nat → Int
  raw : Nat → Nat → List Nat

def sourceBlock (r : Source) (per w x y i : Nat) : Block :=
  let address := offset per w x i
  ⟨channel per i, r.levels y address, r.raw y address⟩

def rowOf (per : Nat) (p : Place) := if p.part = 0 then p.y / per else p.y

def scanBlock (r : Source) (per w : Nat) (p : Place) : Block :=
  let a := address per w p
  let y := rowOf per p
  ⟨p.part, r.levels y a, r.raw y a⟩

def emit (r : Source) (per w : Nat) (xy : Nat × Nat) :=
  (List.range (per * per + 2)).map (sourceBlock r per w xy.1 xy.2)

variable {per w h x y i : Nat}

theorem row (size : per = 1 ∨ per = 2) (inside : i < per * per + 2) (x y : Nat) :
    rowOf per (location per x y i) = y := by
  rcases size with rfl | rfl
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [location, channel, rowOf]
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [location, channel, rowOf] <;> omega

theorem block (r : Source) (size : per = 1 ∨ per = 2) (col : x < w)
    (inside : i < per * per + 2) (y : Nat) :
    scanBlock r per w (location per x y i) = sourceBlock r per w x y i := by
  obtain ⟨part, _, atBlock, _⟩ := located size col inside y
  simp only [scanBlock, sourceBlock, part, atBlock, row size inside]

theorem unitBlocks (s : HeaderNames.Scan) (r : Source) (size : per = 1 ∨ per = 2)
    (col : x < w) (y : Nat) :
    (unit (parts s per) x y).map (scanBlock r per w) = emit r per w (x, y) := by
  rw [order s size, List.map_map]
  exact List.map_congr_left fun _ h => block r size col (List.mem_range.mp h) y

theorem chunk (s : HeaderNames.Scan) (r : Source) (size : per = 1 ∨ per = 2)
    (xy : List (Nat × Nat)) (cols : ∀ p ∈ xy, p.1 < w) :
    ((xy.map fun p => unit (parts s per) p.1 p.2).flatten.map (scanBlock r per w)) =
      xy.flatMap (emit r per w) := by
  induction xy with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    have first : x < w := cols (x, y) (by simp)
    rw [List.map_cons, List.flatten_cons, List.map_append, List.flatMap_cons,
      unitBlocks s r size first y, ih (fun p hp => cols p (List.mem_cons_of_mem _ hp))]

theorem frame (s : HeaderNames.Scan) (r : Source) (size : per = 1 ∨ per = 2) (w h : Nat) :
    (interleaved (parts s per) w h).flatten.map (scanBlock r per w) =
      (places w h).flatMap (emit r per w) := by
  apply chunk s r size
  rintro ⟨x, y⟩ member
  exact (places_inside member).1

theorem gray (r : Source) (w h : Nat) :
    (Jpeg.alone w h).flatten.map (scanBlock r 1 w) =
      (places w h).map (fun p => (⟨0, r.levels p.2 p.1, r.raw p.2 p.1⟩ : Block)) := by
  unfold Jpeg.alone
  induction places w h with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [List.map_cons, List.flatten_cons, List.map_append, List.map_cons, ih]
    simp [scanBlock, rowOf, address, Nat.mod_one]
/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row

/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block

/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.unitBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unitBlocks

/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chunk

/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame

/-- info: 'Kotsubu.Spec.Jpeg.SequentialStrip.gray' depends on axioms: [propext] -/
#guard_msgs in #print axioms gray

end Kotsubu.Spec.Jpeg.SequentialStrip
