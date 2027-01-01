import Spec.Files
import Spec.Loss

/-! # The values for which a lossy file stands

Loss.lean compares values with a source. Here is how to get them from a file. Decoders calculate some of this less
exactly, and that counts neither for a file nor against it. -/

namespace Kotsubu.Spec

open Loss

/- ---- JPEG ---- -/

/-- cos(k · π / 16) for k from 0 to 7, times 2^512. Each one is less than 8 off: it comes from the cosine of twice the
    angle, and a square root makes an error at most 1.3 times as large. -/
def longCosines : Array Int :=
  let one : Int := 2 ^ 512
  let half (cosine : Int) : Int := natRoot ((one + cosine) * one / 2).toNat
  let c4 := half 0
  let (c2, c6) := (half c4, half (-c4))
  #[one, half c2, c2, half c6, c4, half (-c6), c6, half (-c2)]

#guard (List.range 8).all fun k => distance (longCosines[k]! / 2 ^ 512) (sixteenth k) < 1 / 2 ^ 60

/-- The sample in this column and row of a square with these strengths, before it's cut off (T.81, A.3.3 and A.3.1):
    the nearest whole number, or the larger one of two.

    2 · cos a · cos b is cos (a + b) + cos (a - b). So 8 samples are a sum of these eight cosines, with a whole number of
    each one. No such sum is a fraction, except if only the first cosine is in it, which is 1. So only then can a sample be in the
    middle between two whole numbers, and the calculation is exact there. All others are far enough from the
    middle for 512 bits: there are at most 2^33 of each cosine, and the product of a sum with its seven conjugates is a
    whole number, up to a small power of 2. -/
def sampleOf (strengths : List (Nat × Int)) (column row : Nat) : Int :=
  let add (counts : Array Int) (angle : Nat) (n : Int) : Array Int :=
    let k := angle % 32
    let k := if k > 16 then 32 - k else k
    if k < 8 then counts.modify k (· + n) else if k > 8 then counts.modify (16 - k) (· - n) else counts
  let counts := strengths.foldl (init := (Array.replicate 8 0).set! 0 (8 * 128)) fun counts (k, strength) =>
    let angle (wave place : Nat) := if wave = 0 then 4 else (2 * place + 1) * wave
    let (a, b) := (angle (k % 8) column, angle (k / 8) row)
    add (add counts (a + b) strength) (max a b - min a b) strength
  if (counts.toList.drop 1).all (· = 0) then (counts[0]! + 4) / 8 else
    ((counts.zipWith (· * ·) longCosines).foldl (· + ·) 0 + 4 * 2 ^ 512) / (8 * 2 ^ 512)

-- The mean alone: 4 of 8 are half a level. The next wave is 1 / 4 · cos(π / 16) · √(1 / 2) times its strength.
#guard [3, 4, -4, -5].map (fun mean => sampleOf [(0, mean)] 0 0) = [128, 129, 128, 127]
#guard [2, 3].map (fun strength => sampleOf [(1, strength)] 0 0) = [128, 129] && sampleOf [(1, 3)] 7 0 = 127

/-- The samples of a component with whole numbers from 0 to 255, without those behind the edge -/
def Photo.whole (p : Photo) (c : Component) : Grid Nat :=
  let squares := c.squares.map fun levels =>
    let strengths := (c.strengths false levels).toList.zipIdx.filterMap fun (strength, k) => if strength = 0 then none else some (k, strength)
    Array.ofFn fun i : Fin 64 => (min 255 (sampleOf strengths (i % 8) (i / 8))).toNat
  .make ((p.w * c.across + p.across - 1) / p.across) ((p.h * c.down + p.down - 1) / p.down) fun x y =>
    (squares.at (x / 8) (y / 8))[8 * (y % 8) + x % 8]!

/-- What a JPEG file stands for. A gray one has no colors, so both are 128. None if its colors belong to other
    pixels than 1 × 1 or 2 × 2, or aren't brightness and two differences. -/
def Photo.values (p : Photo) : Option Values :=
  let exact (g : Grid Nat) : Grid Rat := g.map fun (sample : Nat) => (sample : Rat)
  if p.bits ≠ 8 then none else
  match p.space, p.components with
  | .gray, [y] => some { y := exact (p.whole y), shared := true, tints := .make ((p.w + 1) / 2) ((p.h + 1) / 2) fun _ _ => (128, 128) }
  | .ycc, [y, cb, cr] =>
    let fits (n : Nat) : Bool := [cb, cr].all fun c => (y.across, y.down) = (n * c.across, n * c.down)
    if (y.across, y.down) ≠ (p.across, p.down) || !(fits 1 || fits 2) then none else
      let (blue, red) := (p.whole cb, p.whole cr)
      some { y := exact (p.whole y), shared := fits 2, tints := .make blue.w blue.h fun x j => (blue.at x j, red.at x j) }
  | _, _ => none

/- ---- WebP ---- -/

/-- What a WebP file with losses stands for: its samples after the filter for edges -/
def Video.values (v : Video) : Values :=
  { y := v.y.map fun y => (Ycc.mk y.toNat 128 128).full.y
    shared := true
    tints := .make v.u.w v.u.h fun x y => let c := (Ycc.mk 16 (v.u.at x y).toNat (v.v.at x y).toNat).full; (c.cb, c.cr) }

/-- Pixels stand for their own colors. -/
def Loss.valuesOf (p : Picture) : Values :=
  let ycc := p.map fun c => (Light.solid c.r.toNat c.g.toNat c.b.toNat).ycc
  { y := ycc.map (·.y), shared := false, tints := ycc.map fun c => (c.cb, c.cr) }

/-- The same screen with a color for each pixel. Where something was cut off, these are other values. -/
def Loss.Values.apart (v : Values) : Values :=
  let ycc := v.screen.map Light.ycc
  { y := ycc.map (·.y), shared := false, tints := ycc.map fun c => (c.cb, c.cr) }

/- ---- A still picture ---- -/

def Image.values : Image → Option Values
  | .pixels p => some (valuesOf (p.map Light.color))
  | .video v => some v.values
  | .photo p => p.values

/-- What a file without alpha has to show: the picture in front of white, with 8 bits again -/
def Picture.onWhite (p : Picture) : Picture := p.map fun c => (c.light.over (.solid 255 255 255)).color

/-- **Is this image right for a picture of the same size, at this quality?** Its errors are small enough. The choice says how to compare the
    colors. `now` is the opacity of the image, if that isn't the one of the picture. -/
def Image.right (image : Image) (quality : Nat) (want : Picture) (choice : Choice) (now : Option (Grid Rat) := none) : Bool :=
  let (want, jpeg) := match image with | .photo _ => (want.onWhite, true) | _ => (want, false)
  image.size = (want.w, want.h) && image.values.any fun values => Loss.right want quality values jpeg choice now

/- ---- The screens of an animation ---- -/

/-- What one sees of a pixel: its color from 0 to 255, and its opacity from 0 to 255. None if two frames are mixed there. -/
abbrev Seen := Option (Light × Rat)

/-- What a frame shows. Shared colors are mixed inside of the frame. -/
def Image.looks (image : Image) : Grid Seen :=
  match image with
  | .pixels p => p.map fun c => some (if c.a = 0 then .solid 0 0 0 else .solid (c.r * 255 / c.a) (c.g * 255 / c.a) (c.b * 255 / c.a), c.a)
  | .video v =>
    let colors := v.values.screen
    .make v.w v.h fun x y => some (colors.at x y, match v.alpha with | some alpha => (alpha.at x y).toNat | none => 255)
  | .photo p => .make p.w p.h fun _ _ => none

/-- The screen with this frame. If it's in front and one sees through it, a pixel only has a verdict if one of the two
    frames shows nothing there. -/
def Step.puts (s : Step) (frame before : Grid Seen) : Grid Seen :=
  .make before.w before.h fun x y =>
    let behind := before.at x y
    if !s.place.has x y then behind else
      match frame.at (x - s.place.x) (y - s.place.y), behind with
      | some (color, a), some (_, b) => if !s.front || a = 255 || b = 0 then some (color, a) else if a = 0 then behind else none
      | some (color, a), none => if !s.front || a = 255 then some (color, a) else none
      | none, _ => none

/-- What somebody sees after each step -/
def shownScreens : List Step → (before : Grid Seen) → List (Grid Seen)
  | [], _ => []
  | s :: steps, before =>
    let now := s.puts s.image.looks before
    let after : Grid Seen := match s.after with
      | .keep => now
      | .clear => .make now.w now.h fun x y => if s.place.has x y then some (.solid 0 0 0, 0) else now.at x y
      | .restore => before
    now :: shownScreens steps after

end Kotsubu.Spec
