import Spec.JpegBaseline

/-! # The sequential scan in a JPEG returned as a Movie

The header program supplies the selectors and sampling factors. The block
and byte programs meet at the input to a block and on return from the scan.
What reaches the picture is the visible part of the final coefficient grids. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open TablesSame
open Broken (Both Scanned)

/-- Data supplied by the definition at the last SOS. In particular this is
    the only scan in a single-scan file. -/
structure PhotoScan (f : File) (first count : Nat) (seg : Segment) (pic : Photo) (s : Jpeg.State)
    (frame : Frame) (band : Band) (cs : List Channel) (ps : List Part) (final : Array Squares) : Prop where
  start : Started s frame seg.data band cs ps
  names : PartNames frame seg.data ps
  order : OrderedScan f first count seg (orderOf s frame band cs ps seg.coded) final
  fit : FitsFrame (frameSource f first count)
  shape : FrameShape (frameSource f first count) frame
  photo : Shown (afterScan frame cs final) pic
  have_components : ∃ component, ChosenComponents frame seg.data component

theorem file_blocks {f : File} {m : Movie} (small : f.size < 2 ^ 31) (read : readJpeg f = .ok m) :
    ∃ i all p, start f = .ok i ∧ segments f i f.size = .ok all ∧ photo all = .ok p ∧
      m.steps = [{ place := ⟨0, 0, p.w, p.h⟩, image := .photo p }] ∧
      (p.progressive = false → p.bits = 8 →
        ∀ (front : List Segment) (seg : Segment) (back : List Segment), all = front ++ seg :: back →
          seg.marker = 0xda → (∀ t ∈ back, t.marker ≠ 0xda) →
          ∃ s frame band cs ps final, PhotoScan f i front.length seg p s frame band cs ps final) := by
  obtain ⟨i, all, p, first, -, parsed, -, valid, output, -⟩ := file_steps read
  refine ⟨i, all, p, first, parsed, valid, output, ?_⟩
  intro sequential bits front seg back cut scan last
  obtain ⟨s, frame, band, cs, ps, final, began, names, order, fits, shape, shown, components, -⟩ :=
    last_scan small parsed valid sequential bits cut scan last
  exact ⟨s, frame, band, cs, ps, final, began, names, order, fits, shape, shown, components⟩

section
variable {f : File} {first count : Nat} {seg : Segment} {pic : Photo} {s : Jpeg.State}
  {frame : Frame} {band : Band} {cs : List Channel} {ps : List Part} {final : Array Squares}
  {component edge : Nat → Nat} {any : Any} {bytes : ScanFollowed.Any} {data : Nat → Nat}
  {j : Nat} {t : ScanFollowed.State} {w : State}

/-- The block read at this bit belongs to the corresponding component
    row. The final photo keeps its levels if it is visible. Even a padding
    block needs its own space and updates the predictor of its component. -/
theorem PhotoScan.block (scan : PhotoScan f first count seg pic s frame band cs ps final)
    (chosen : ChosenComponents frame seg.data component)
    (edges : Edges frame (octet seg.data 0) component edge)
    {strip : Strip} {mh mv : Nat} {width height : Nat → Nat}
    (grid : ScanGrid frame strip mh mv width height)
    (scanned : Scanned (orderOf s frame band cs ps seg.coded) f data bytes (firstData f first count))
    (path : Both (orderOf s frame band cs ps seg.coded) component any f data bytes (firstData f first count) j t w)
    {k x y : Nat} (here : w.saidWalk.part = k) (inside : k < edge (octet seg.data 0))
    (col : w.saidWalk.x = x) (row : w.saidWalk.y = y)
    (column : x < (orderOf s frame band cs ps seg.coded).across) (line : y < (orderOf s frame band cs ps seg.coded).down)
    (left : s.interval = 0 ∨ w.saidWalk.done < s.interval) :
    let o := orderOf s frame band cs ps seg.coded
    ∃ i p shown, InBlock o edge x y k i p ∧ pic.components[component i]? = some shown ∧
      let codes := octet seg.data (2 + 2 * i)
      let next := followed o component any w (stream seg.coded) w.saidWalk.bit i
      let loc := Strip.slot component edge x k i ps.length p
      let place := blockPlace i (k - edge i) ps.length x y p
      Selected f first count (codes / 16) (codes / 16) p.dc ∧
      Selected f first count (4 + codes % 16) (16 + codes % 16) p.ac ∧
      Known o component final w next (stream seg.coded) w.saidWalk.bit k i place ∧
      Both o component any f data bytes (firstData f first count) j t next ∧
      strip.Fits loc ∧ place.x = loc.col ∧ place.y = y * extent ps.length p.down + loc.row ∧
      (place.x < shown.squares.w → place.y < shown.squares.h →
        shown.squares.at place.x place.y = rows (cell final place)) ∧
      (∀ u l a q byte, InBlock o edge u y l a q → u < o.across → strip.Holds loc byte →
        strip.Holds (Strip.slot component edge u l a ps.length q) byte → x = u ∧ k = l) := by
  obtain ⟨i, p, atBlock, dc, ac, levels, after⟩ :=
    block_levels scan.order scan.names scan.start chosen edges scanned path here inside col row column line left
  obtain ⟨shown, found, picture⟩ := atBlock.shown scan.order.right scan.names scan.start chosen scan.photo
  have layout := (grid.for_frame scan.fit scan.shape).1
  obtain ⟨fit, columnOf, rowOf, wide, -⟩ := layout.slot_fits scan.names chosen scan.start edges atBlock column
  refine ⟨i, p, shown, atBlock, found, dc, ac, ?_, ?_, fit, columnOf, rowOf, picture, ?_⟩
  · with_reducible exact levels
  · with_reducible exact after
  intro u l a q byte other before mem also
  have fits := (layout.slot_fits scan.names chosen scan.start edges other before).1
  exact Strip.own_byte grid.packed (scan.names.numbers chosen) atBlock other wide fit fits mem also

/-- The return of read_picture on an ordered input cannot be a refusal.
    Its position is the start of the marker found directly in the file. -/
theorem PhotoScan.end_position (scan : PhotoScan f first count seg pic s frame band cs ps final)
    (chosen : ChosenComponents frame seg.data component) {result : Int} {pos watched mark : Nat}
    (reads : ∀ i, i < f.size → data i = ScanPlaces.at0 f i)
    (byte : bytes.scanByte = watched) (marker : bytes.mark = mark) (small : watched < 2 ^ 31) (few : mark < 2 ^ 31)
    (path : Both (orderOf s frame band cs ps seg.coded) component any f data bytes (firstData f first count) j t w)
    (report : Reported (orderOf s frame band cs ps seg.coded) t w result pos) :
    result = 0 ∧ j + 1 = seg.coded.length ∧ pos = seek f f.size (firstData f first count) := by
  obtain ⟨ok, last, -, -, found⟩ :=
    picture_end scan.order (scan.names.numbers chosen) (scan.order.scanned reads byte marker small few) path report
  exact ⟨ok, last, found⟩
end

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.file_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_blocks
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.PhotoScan.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhotoScan.block
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.PhotoScan.end_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PhotoScan.end_position
end Kotsubu.Spec.Jpeg.WalkFollowed
