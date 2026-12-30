import Spec.JpegLaneWalk

/-! # A block handed over by a lane, in the final photo

Part and column identify one slot of the output strip. For a block
beyond an image edge this slot is still there and the predictors still
change, but the photo does not show it.
-/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)

variable {f : File} {first count : Nat} {seg : Segment} {pic : Photo} {s : Jpeg.State}
  {frame : Frame} {band : Band} {cs : List Channel} {ps : List Part} {final : Array Squares}
  {component edge : Nat → Nat} {any : Any} {buf : ScanFollowed.Any} {input : Nat → Nat}
  {j : Nat} {t : ScanFollowed.State} {w : State} {a : Trial} {i : Nat}

theorem visible (photo : PhotoScan f first count seg pic s frame band cs ps final)
    (chosen : ChosenComponents frame seg.data component)
    (edges : Edges frame (octet seg.data 0) component edge)
    {strip : Strip} {mh mv : Nat} {width height : Nat → Nat}
    (grid : ScanGrid frame strip mh mv width height)
    (scan : Scanned (orderOf s frame band cs ps seg.coded) f input buf (firstData f first count))
    (path : Path (orderOf s frame band cs ps seg.coded) component any f input buf (firstData f first count) j t w)
    (use : Accepted (orderOf s frame band cs ps seg.coded) f input (firstData f first count) w a i)
    {x y : Nat} (inside : a.part < edge (octet seg.data 0)) (col : w.saidWalk.x = x) (row : w.saidWalk.y = y) :
    let o := orderOf s frame band cs ps seg.coded
    ∃ p shown, InBlock o edge x y a.part i p ∧ pic.components[component i]? = some shown ∧
      let next := a.take o component any w i
      let loc := Strip.slot component edge x a.part i ps.length p
      let place := blockPlace i (a.part - edge i) ps.length x y p
      (∃ dc : Int, (cell final place)[0]? = some dc ∧
        (next.saidWalk.sum (component i) : Int) % 2 ^ 16 = dc % 2 ^ 16 ∧ -1024 ≤ dc ∧ dc ≤ 1023) ∧
      (∀ k, 0 < k → k < 64 → (cell final place)[k]? = some ((a.square o i).levels k)) ∧
      Path o component any f input buf (firstData f first count) j t next ∧
      strip.Fits loc ∧ place.x = loc.col ∧ place.y = y * extent ps.length p.down + loc.row ∧
      (place.x < shown.squares.w → place.y < shown.squares.h →
        shown.squares.at place.x place.y = rows (cell final place)) ∧
      (∀ u k b q byte, InBlock o edge u y k b q → u < o.across → strip.Holds loc byte →
        strip.Holds (Strip.slot component edge u k b ps.length q) byte → x = u ∧ a.part = k) := by
  have ordered := path.ordered photo.order (photo.names.numbers chosen) scan
  have right := use.column
  have below := use.row
  rw [col] at right
  rw [row] at below
  obtain ⟨b, p, shown, atBlock, found, -, -, known, -, fit, cx, cy, picture, own⟩ :=
    photo.block chosen edges grid scan ordered use.part inside col row (Int.ofNat_lt.mp right) (Int.ofNat_lt.mp below) use.left
  have same := Option.some.inj (atBlock.kind.symm.trans use.kind)
  subst b
  have complete := use.complete scan
  have chunks : (orderOf s frame band cs ps seg.coded).segments = seg.coded := rfl
  refine ⟨p, shown, atBlock, found, ?_, ?_, .lane path use, fit, cx, cy, picture, own⟩
  · obtain ⟨dc, here, eq⟩ := known.first
    refine ⟨dc, here, ?_, known.range dc here⟩
    have update := complete.same_step (any := any) (component := component) use.here
    rw [chunks] at update
    rw [update, eq]
    omega
  · intro k pos lt
    have ac := known.levels k pos lt
    have square := complete.stream_square
    rw [chunks] at square
    rw [use.here, square] at ac
    simp only [Places.State.shift] at ac
    with_reducible exact ac

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visible

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
