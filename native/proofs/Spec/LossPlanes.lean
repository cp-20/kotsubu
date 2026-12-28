import Spec.LossFiles
import Spec.Resize

/-! # A smaller picture made from planes

JPEG files and lossy WebP files store brightness and colors, and not red, green and blue. A program can make these planes smaller, or first
get pixels from them and make those smaller. The results differ, mostly next to strong colors: pixels are cut off at 0 and
255 before the reduction, and planes are not. Neither of both is the original. So a lossy result may follow either one, but the whole file has
to follow the same.

This is only for opaque still pictures. The kernel is the same one as for pixels, Lanczos. If a picture keeps its size, its planes count, too: the
result can still have fewer colors than the source, and then they come from these planes.

Brightness from 0 to 255 means black to white, and the values of colors have the same range. The kernel can go beyond both ends next to sharp edges.
This is no part of the picture, so the smaller planes end at 0 and 255, as smaller pictures made from pixels do. -/

namespace Kotsubu.Spec

open Loss

/-- How much each sample counts for each new value, as a part of 1 -/
def Axis.lanczos (a : Axis) : Array (List (Nat × Rat)) := Array.ofFn fun i : Fin a.pixels =>
  let shares := (List.range a.count).map (Kernel.lanczos.share a i)
  let all := total shares
  shares.zipIdx.filterMap fun (share, j) => if share = 0 then none else some (j, short (share / all))

/-- A plane for a picture with so many columns and rows, with a value for each `per` × `per` pixels. extent: how many samples the picture covers. The last one
    can have only a part of it.

    If the number of pixels is odd, the last value of the result is for a single column or row, and has nothing behind it. Turned around by the
    `orientation`, that is the first one here. -/
def Grid.reduced (g : Grid Rat) (extent : Rat × Rat) (columns rows orientation : Nat) (per : Nat := 1) : Grid Rat :=
  let axis (samples : Nat) (extent : Rat) (pixels : Nat) (mirrored : Bool) : Axis :=
    let count := (pixels + per - 1) / per
    let pixel := extent / pixels
    { samples, step := per * pixel, pixels := count, first := if mirrored then -((count * per - pixels : Nat) * pixel) else 0 }
  let across := (axis g.w extent.1 columns ([2, 3, 7, 8].contains orientation)).lanczos
  let down := (axis g.h extent.2 rows ([3, 4, 6, 7].contains orientation)).lanczos
  let (columns, rows) := (across.size, down.size)
  let lines : Grid Rat := .make columns g.h fun x j => short (total (across[x]!.map fun (i, part) => part * g.at i j))
  .make columns rows fun x y => short (total (down[y]!.map fun (j, part) => part * lines.at x j))

/-- The planes of a source: brightness, blue and red, each with its samples from 0 to 255 and how many of them the picture covers. The brightness of
    a WebP file can go beyond both ends.

    The longest waves of a JPEG file are enough for a small picture (`Photo.samples`). So a square has 1, 2, 4 or 8 samples in each
    direction: the fewest with which there is at least one for each new value. If `shared` is true, the result has one color for 2 × 2 pixels. -/
def Image.planes (image : Image) (columns rows : Nat) (shared : Bool) : Option (List (Grid Rat × Rat × Rat)) :=
  match image with
  | .pixels _ => none
  | .video v => if v.alpha.isSome then none else
    let values := v.values
    let half : Rat × Rat := ((v.w : Rat) / 2, (v.h : Rat) / 2)
    some [(values.y, v.w, v.h), (values.tints.map (·.1), half), (values.tints.map (·.2), half)]
  | .photo p =>
    if p.bits ≠ 8 || p.space ≠ .ycc then none else
    some (p.components.zipIdx.map fun (c, i) =>
      let each := if shared && i ≠ 0 then 2 else 1
      let extent (n : Nat) : Rat × Rat := (p.w * c.across * n / (8 * p.across : Nat), p.h * c.down * n / (8 * p.down : Nat))
      let n := ([1, 2, 4].find? fun n => columns ≤ each * (extent n).1 && rows ≤ each * (extent n).2).getD 8
      ((p.samples c n false).map fun sample => ((sample + 1 / 2).floor : Rat), extent n))

/-- The source of a result with `outW` × `outH` pixels, made from planes. Each pixel gets values of its own. If the result has one color for
    2 × 2 pixels (`shared`), the planes of colors also get so small at once. -/
def Movie.fromPlanes (source : Movie) (outW outH : Nat) (shared : Bool) : Option Source :=
  let o := source.orientation
  let (columns, rows) := if o < 5 then (outW, outH) else (outH, outW)
  match source.steps with
  | [step] =>
    match step.image.planes columns rows shared with
    | some planes =>
      let cut (x : Rat) := max 0 (min 255 x)
      let made (per : Nat) := planes.map fun (plane, extent) => (turned o (plane.reduced extent columns rows o per)).map cut
      match made 1, made 2 with
      | [y, blue, red], [_, blues, reds] => some
        { levels := .make outW outH fun i j =>
            let r := y.at i j + 1.402 * (red.at i j - 128)
            let b := y.at i j + 1.772 * (blue.at i j - 128)
            (r, (y.at i j - 0.299 * r - 0.114 * b) / 0.587, b)
          seen := .make outW outH fun _ _ => 1
          shared := if shared then some (.make blues.w blues.h fun i j => (blues.at i j, reds.at i j)) else none }
      | _, _ => none
    | none => none
  | _ => none

/-- Is this image right for a source made from planes? -/
def Image.follows (image : Image) (quality : Nat) (source : Movie) (choice : Choice) : Bool :=
  let jpeg := match image with | .photo _ => true | _ => false
  image.values.any fun values => (source.fromPlanes image.size.1 image.size.2 values.shared).any fun want => rightFor want quality values jpeg choice

end Kotsubu.Spec
