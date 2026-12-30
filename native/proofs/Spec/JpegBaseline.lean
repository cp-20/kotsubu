import Spec.JpegStrip
import Spec.JpegLastScan

/-! # One frame between its file header and the row buffer

The file, the reader's component numbers and its one band of coefficient
rows use three different orders. This file relates them before a block is
written. No sampling factors are inferred from the dimensions of an image. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open TablesSame

/-- PEAK_FACTOR has a lower bound, upper bounds, and a witness. -/
structure Peak (values : List Nat) (top : Nat) : Prop where
  one : 1 ≤ top
  covers : ∀ v ∈ values, v ≤ top
  attained : top = 1 ∨ top ∈ values

private theorem peak_fold {top seed : Nat} {values : List Nat}
    (lo : seed ≤ top) (covers : ∀ v ∈ values, v ≤ top)
    (hit : top = seed ∨ top ∈ values) : values.foldl max seed = top := by
  induction values generalizing seed with
  | nil => simp at hit; exact hit.symm
  | cons v vs ih =>
    have high := covers v (by simp)
    refine ih (seed := max seed v) (by omega) (fun a ha => covers a (by simp [ha])) ?_
    simp only [List.mem_cons] at hit
    rcases hit with eq | eq | mem
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr mem

/-- The maximum of the factors that C sees. Only a frame with one
    component changes its factors. -/
theorem Peak.normalized {values : List Nat} {top : Nat}
    (peak : Peak (values.map (extent values.length)) top) :
    top = extent values.length (values.foldl max 1) := by
  have same := peak_fold peak.one peak.covers peak.attained
  by_cases one : values.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp one
    simpa [extent] using same.symm
  · have unchanged : extent values.length = id := by funext v; simp [extent, one]
    simpa [unchanged] using same.symm

/-- The sampling maxima, rectangular extents and padded stride in
    ONE_SCAN_GRID. The lengths are all in blocks, before scaling. -/
structure ScanGrid (frame : Frame) (s : Strip) (mh mv : Nat) (width height : Nat → Nat) : Prop where
  count : s.count = frame.channels.length
  packed : s.Packed
  horizontal : Peak ((frame.channels.map (·.across)).map (extent frame.channels.length)) mh
  vertical : Peak ((frame.channels.map (·.down)).map (extent frame.channels.length)) mv
  row : ∀ i c, frame.channels[i]? = some c →
    let h := extent frame.channels.length c.across
    let v := extent frame.channels.length c.down
    s.height i = v ∧ width i = ceil (frame.w * h) (8 * mh) ∧ height i = ceil (frame.h * v) (8 * mv) ∧
    s.stride i = ((ceil frame.w (8 * mh) * h + 7) / 8) * 8

private theorem maximum_positive (l : List Nat) (seed : Nat) (pos : 0 < seed) : 0 < l.foldl max seed := by
  induction l generalizing seed with
  | nil => exact pos
  | cons a l ih => exact ih _ (by omega : 0 < max seed a)

/-- The visible sizes and the space for padded MCUs, including a one-component
    SOF that names factors greater than one. -/
theorem ScanGrid.for_frame {frame : Frame} {source : File} {s : Strip} {mh mv : Nat}
    {width height : Nat → Nat} (grid : ScanGrid frame s mh mv width height)
    (fits : FitsFrame source) (shape : FrameShape source frame) :
    s.ForFrame frame ∧ ∀ i c, frame.channels[i]? = some c → (width i, height i) = frame.size c := by
  have wide : 0 < frame.across := by rw [shape.across]; exact maximum_positive _ _ (by decide)
  have tall : 0 < frame.down := by rw [shape.down]; exact maximum_positive _ _ (by decide)
  have w : mh = extent frame.channels.length frame.across := by
    rw [shape.across]
    simpa only [List.length_map] using
      (Peak.normalized (values := frame.channels.map (·.across)) (top := mh) (by simpa using grid.horizontal))
  have h : mv = extent frame.channels.length frame.down := by
    rw [shape.down]
    simpa only [List.length_map] using
      (Peak.normalized (values := frame.channels.map (·.down)) (top := mv) (by simpa using grid.vertical))
  have single (i : Nat) (c : Channel) (found : frame.channels[i]? = some c) (one : frame.channels.length = 1) :
      frame.size c = (ceil frame.w 8, ceil frame.h 8) := by
    obtain ⟨a, only⟩ := List.length_eq_one_iff.mp one
    have mem := List.mem_of_getElem? found
    simp only [only, List.mem_singleton] at mem
    exact Strip.gray_size fits shape (by rw [only, mem])
  refine ⟨⟨grid.packed, grid.count, wide, fun i c found => (grid.row i c found).1, ?_⟩, ?_⟩
  · intro i c found
    have padded := (grid.row i c found).2.2.2
    rw [padded, w]
    split
    · next one =>
      simp only [single i c found one, extent, one, ↓reduceIte, Nat.mul_one]
      omega
    · next more =>
      simp only [extent, ite_eq_right more]
      omega
  · intro i c found
    obtain ⟨-, cols, rows, -⟩ := grid.row i c found
    rw [cols, rows, w, h]
    by_cases one : frame.channels.length = 1
    · simp [extent, one, single i c found one]
    · simp only [extent, ite_eq_right one, visible_extent wide, visible_extent tall, Frame.size]

private theorem in_grid {x y w h : Nat} (hx : x < w) (hy : y < h) : y * w + x < w * h := by
  have le := Nat.mul_le_mul_right w (show y + 1 ≤ h from hy)
  rw [Nat.succ_mul, Nat.mul_comm h w] at le
  omega

/-- A block in the MCU order is still present after all intervals.
    In particular, cell does not have to fall back to the blank block. -/
theorem InBlock.final_cell {o : Order} {edge : Nat → Nat} {x y k i : Nat} {p : Part}
    {final : Array Squares} {g : Squares} (atBlock : InBlock o edge x y k i p)
    (right : o.Right final) (found : final[i]? = some g) :
    let place := blockPlace i (k - edge i) o.scan.parts.length x y p
    place.x < g.w ∧ place.y < g.h ∧ cell final place = g.at place.x place.y := by
  let place := blockPlace i (k - edge i) o.scan.parts.length x y p
  obtain ⟨unit, index, entry⟩ := Option.bind_eq_some_iff.mp atBlock.place
  have inside : place ∈ o.units.flatten :=
    List.mem_flatten.mpr ⟨unit, List.mem_of_getElem? index, List.mem_of_getElem? entry⟩
  obtain ⟨old, first, wide, tall⟩ := right.inside _ inside
  change o.squares[i]? = some old at first
  have equal := congrArg (fun a => a[i]?) (intervals_shape _ _ _ _ right.read)
  simp only [shape, Array.getElem?_map, first, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at equal
  have col : place.x < g.w := equal.1.symm ▸ wide
  have row : place.y < g.h := equal.2.symm ▸ tall
  have room : place.y * g.w + place.x < g.values.size := by rw [g.size]; exact in_grid col row
  refine ⟨col, row, ?_⟩
  have h : final[place.part]? = some g := found
  change cell final place = g.at place.x place.y
  simp [cell, h, Grid.at, Grid.get?, col, row, room]

/-- A visible square sent to the photo has exactly the same levels that
    block_levels reads, rearranged from zigzag order into rows. -/
theorem InBlock.shown {s : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} {coded : List File} {component edge : Nat → Nat}
    {final : Array Squares} {x y k i : Nat} {p : Part} {photo : Photo}
    (atBlock : InBlock (orderOf s frame band cs ps coded) edge x y k i p)
    (right : (orderOf s frame band cs ps coded).Right final)
    (names : PartNames frame data ps) (began : Started s frame data band cs ps)
    (chosen : ChosenComponents frame data component) (out : Shown (afterScan frame cs final) photo) :
    let place := blockPlace i (k - edge i) ps.length x y p
    ∃ shown, photo.components[component i]? = some shown ∧
      (place.x < shown.squares.w → place.y < shown.squares.h →
        shown.squares.at place.x place.y = rows (cell final place)) := by
  let place := blockPlace i (k - edge i) ps.length x y p
  have inside : i < ps.length := (List.getElem?_eq_some_iff.mp atBlock.chosen).1
  obtain ⟨c, installed, found⟩ := began.installed names chosen right inside
  obtain ⟨shown, result, made⟩ := out _ _ installed
  have value : cell final place = c.squares.at place.x place.y := (atBlock.final_cell right found).2.2
  refine ⟨shown, result, ?_⟩
  let size := (afterScan frame cs final).size c
  change place.x < shown.squares.w → place.y < shown.squares.h →
    shown.squares.at place.x place.y = rows (cell final place)
  rw [made, value]
  intro col row
  change place.x < size.1 at col
  change place.y < size.2 at row
  have room := in_grid col row
  simp only [Grid.at, Grid.get?, Grid.make]
  simp [size] at col row room
  simp [col, row, room, column_of col, row_of col]

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.InBlock.shown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms InBlock.shown
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.ScanGrid.for_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ScanGrid.for_frame
end Kotsubu.Spec.Jpeg.WalkFollowed
