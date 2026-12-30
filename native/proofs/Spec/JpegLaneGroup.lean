import Spec.JpegLanePiece
import Spec.JpegLanePhoto

/-! # The coefficients at any position of a joined list

Find the state immediately before one arbitrary record, even at a splice
in the middle of an MCU. Its first coefficient comes from the sum for its
component over just this prefix. Its other coefficients come from this
window. Both refer to the same square in the strip and in the photo. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)

variable {o : Order} {f : File} {input component edge : Nat → Nat} {pos : Nat} {start finish : Point}
  {b : Block} {earlier later : List Block} {x y : Nat} {done : Int} {w : State} {any : Any}
  {final : Array Squares} {buf : ScanFollowed.Any} {j : Nat} {t : ScanFollowed.State}

/-- If there is still a block, there is another column in this group. -/
theorem Chain.remaining (chain : Chain o f input pos start (b :: later) finish)
    (atEnd : finish.part = 0) : start.units < finish.units := by
  have len := chain.length
  rw [List.length_cons, atEnd] at len
  apply Nat.lt_of_not_ge
  intro le
  have := Nat.mul_le_mul_right o.kinds.length le
  omega

/-- Advance only as far as the selected block. No assumption that the
    prefix or suffix ends between components or whole MCUs is needed. -/
theorem Chain.record (chain : Chain o f input pos start (earlier ++ b :: later) finish)
    (right : o.Right final) (numbers : Numbers o component) (atEnd : finish.part = 0)
    (room : x + finish.units ≤ o.across) (line : y < o.down)
    (left : o.interval = 0 ∨ done + finish.units ≤ o.interval)
    (here : start.Here x y done w) (path : Path o component any f input buf pos j t w) :
    let state := earlier.foldl (Block.read o component any) w
    ∃ p, Chain o f input pos start earlier p ∧ Ready o f input pos p b ∧
      p.Here x y done state ∧ Path o component any f input buf pos j t state ∧
      Accepted o f input pos state b.trial b.kind ∧
      ∀ channel, low state channel = earlier.foldl (Block.add component channel) (low w channel) := by
  induction earlier generalizing start w with
  | nil =>
    simp only [List.foldl_nil]
    have col := here.column
    have row := here.row
    have todo := here.left
    have room' := chain.remaining atEnd
    cases chain with
    | step entry tail =>
      exact ⟨_, .empty _, entry, here, path,
        ⟨entry.loaded, here.bit.trans entry.start, here.part.trans (congrArg Int.ofNat entry.part),
         entry.kind, by omega, by omega, by omega, entry.finished, entry.inside⟩, fun _ => trivial⟩
  | cons a as ih =>
    rw [List.cons_append] at chain
    have col := here.column
    have row := here.row
    have todo := here.left
    have room' := chain.remaining atEnd
    cases chain with
    | step entry tail =>
      have take : Accepted o f input pos w a.trial a.kind :=
        ⟨entry.loaded, here.bit.trans entry.start, here.part.trans (congrArg Int.ofNat entry.part),
         entry.kind, by omega, by omega, by omega, entry.finished, entry.inside⟩
      obtain ⟨p, before, ready, atBlock, walked, accept, sums⟩ :=
        ih tail (entry.move here) (.lane path take)
      refine ⟨p, .step entry before, ready, atBlock, walked, accept, fun channel => ?_⟩
      rw [List.foldl_cons, List.foldl_cons, ← entry.sum right numbers here.live (any := any)]
      exact sums channel

variable {first count : Nat} {seg : Segment} {pic : Photo} {s : Jpeg.State}
  {frame : Frame} {band : Band} {cs : List Channel} {ps : List Part}

/-- The word stored by a lane, read as the signed 16-bit coefficient.
    The predictor can have passed through any number of modular sums. -/
def signedLevel (n : Int) : Int := (n + 32768) % 65536 - 32768

theorem signed_dc {n dc : Int} (range : -1024 ≤ dc ∧ dc ≤ 1023)
    (same : n % 2 ^ 16 = dc % 2 ^ 16) : signedLevel n = dc := by
  unfold signedLevel
  omega

/-- The list can include padded blocks. They advance the sum just like the
    others. Only the positions inside the component are shown. -/
theorem Chain.coefficients (photo : PhotoScan f first count seg pic s frame band cs ps final)
    (chosen : ChosenComponents frame seg.data component)
    (edges : Edges frame (octet seg.data 0) component edge)
    {strip : Strip} {mh mv : Nat} {width height : Nat → Nat}
    (grid : ScanGrid frame strip mh mv width height)
    (scan : Scanned (orderOf s frame band cs ps seg.coded) f input buf (firstData f first count))
    (path : Path (orderOf s frame band cs ps seg.coded) component any f input buf (firstData f first count) j t w)
    (chain : Chain (orderOf s frame band cs ps seg.coded) f input (firstData f first count)
      start (earlier ++ b :: later) finish)
    (atEnd : finish.part = 0)
    (room : x + finish.units ≤ (orderOf s frame band cs ps seg.coded).across)
    (line : y < (orderOf s frame band cs ps seg.coded).down)
    (left : (orderOf s frame band cs ps seg.coded).interval = 0 ∨
      done + finish.units ≤ (orderOf s frame band cs ps seg.coded).interval)
    (here : start.Here x y done w) (inside : b.trial.part < edge (octet seg.data 0)) :
    let o := orderOf s frame band cs ps seg.coded
    let channel := component b.kind
    let sum := earlier.foldl (Block.add component channel) (low w channel)
    ∃ offset p shown,
      start.units * o.kinds.length + start.part + earlier.length = offset * o.kinds.length + b.trial.part ∧
      InBlock o edge (x + offset) y b.trial.part b.kind p ∧ pic.components[channel]? = some shown ∧
      let loc := Strip.slot component edge (x + offset) b.trial.part b.kind ps.length p
      let place := blockPlace b.kind (b.trial.part - edge b.kind) ps.length (x + offset) y p
      (∃ dc : Int, (cell final place)[0]? = some dc ∧ (sum + b.change) % 2 ^ 16 = dc % 2 ^ 16 ∧
        signedLevel (sum + b.change) = dc) ∧
      (∀ k, 0 < k → k < 64 → (cell final place)[k]? = some ((b.trial.square o b.kind).levels k)) ∧
      strip.Fits loc ∧ place.x = loc.col ∧ place.y = y * extent ps.length p.down + loc.row ∧
      (place.x < shown.squares.w → place.y < shown.squares.h →
        shown.squares.at place.x place.y = rows (cell final place)) ∧
      (∀ u k i q byte, InBlock o edge u y k i q → u < o.across → strip.Holds loc byte →
        strip.Holds (Strip.slot component edge u k i ps.length q) byte → x + offset = u ∧ b.trial.part = k) := by
  have numbers : Numbers (orderOf s frame band cs ps seg.coded) component := photo.names.numbers chosen
  obtain ⟨r, before, ready, found, reached, use, sums⟩ :=
    chain.record photo.order.right numbers atEnd room line left here path
  obtain ⟨p, shown, atBlock, image, dc, ac, _, fit, col, row, view, own⟩ :=
    visible photo chosen edges grid scan reached use (x := x + r.units) inside
      (by rw [Int.natCast_add]; exact found.column) found.row
  have offset := before.length
  rw [ready.part] at offset
  refine ⟨r.units, p, shown, offset, atBlock, image, ?_, ac, fit, col, row, view, own⟩
  obtain ⟨first, cell, eq, range⟩ := dc
  refine ⟨first, cell, ?_⟩
  have update := ready.sum photo.order.right numbers found.live (component b.kind) (any := any)
  rw [sums, Block.add, ite_eq_left rfl] at update
  have same := update.symm.trans eq
  exact ⟨same, signed_dc range same⟩

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.coefficients

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
