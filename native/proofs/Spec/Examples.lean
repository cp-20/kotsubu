import Spec.Contract

/-! # Right and wrong results

Each example has a source, a result and the pictures between. `faults` lists the
claims that are false, so nothing is left for a right result. The wrong results come
from reviews: an earlier version of the contract accepted most of them.

The files here are only the first bytes of a format. The movies are what a reader
would find in them. -/

namespace Kotsubu.Spec.Examples

def token (f : Format) : File := ⟨((match f with
  | .png => [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]
  | .webp => ascii "RIFF....WEBP"
  | .avif => ascii "....ftyp"
  | _ => [0xff, 0xd8, 0xff]).map UInt8.ofNat).toArray⟩

def plain (w h : Nat) (v : α) : Grid α := .make w h fun _ _ => v
def gray (v : UInt8) (a : UInt8 := 255) : Color := ⟨v, v, v, a⟩
def pixel (v : UInt8) (a : UInt8 := 255) : Picture := plain 1 1 (gray v a)
def row (values : List Color) : Picture := .make values.length 1 fun x _ => values[x]!

def frame (p : Picture) (front : Bool := false) (time : Rat := 10) : Step :=
  { place := ⟨0, 0, p.w, p.h⟩, image := .pixels (p.map Color.light) false, front, time }

/-- A picture of the size of the first step, with these steps -/
def movie (steps : List Step) : Movie :=
  let place := (steps.headD (frame (pixel 0))).place
  { w := place.w, h := place.h, steps }

def still (image : Image) : Movie :=
  let (w, h) := image.size
  { w, h, steps := [{ place := ⟨0, 0, w, h⟩, image, time := 0 }] }

def picture (p : Picture) : Movie := movie [frame p]

/-- The names of all false claims for a result with the size of the target -/
def faults (job : Job) (source target : Movie) (b : Between) : List String :=
  let name := match job.format with | .webp => "webp" | .png => "png" | .avif => "avif" | _ => "jpeg"
  let r : Result := { file := token job.format, format := name, contentType := "image/" ++ name
                      w := target.w, h := target.h, frames := target.steps.length }
  ((claims job source target b r).filter (!·.2)).map (·.1)

def png : Job := { file := .empty, format := .png }
def webp (quality : Nat) : Job := { file := .empty, quality }

/-- The pictures between if every frame is a whole picture -/
def frames (all reduced : List Picture) : Between :=
  { frames := all, reduced := reduced.map .pixels }

/- ---- Pictures without losses ---- -/

def copied (p q : Picture) : List String := faults png (picture p) (picture q) (frames [p] [p])

#guard copied (pixel 7) (pixel 7) = []
#guard copied (pixel 7) (pixel 8) = ["a lossless result has exactly the reduced pixels"]
#guard copied (pixel 7) (pixel 7 254) = ["a lossless result has exactly the reduced pixels"]
-- Nobody sees the color of a transparent pixel.
#guard copied (pixel 7 0) (pixel 99 0) = []

/-- The numbers from 1 to 6, turned as orientation 6 says, by a quarter to the right -/
def turnedRight (numbers : List Nat) : List String :=
  let p : Picture := .make 3 2 fun x y => gray (.ofNat (1 + x + 3 * y))
  let q : Picture := .make 2 3 fun x y => gray (.ofNat numbers[2 * y + x]!)
  faults png { picture p with orientation := 6 } (picture q) (frames [p] [q])

#guard turnedRight [4, 1, 5, 2, 6, 3] = []
#guard turnedRight [3, 6, 2, 5, 1, 4] = ["the result has weighted means of the pixels"]

/- ---- Smaller pictures ---- -/

def smaller (k : Kernel) (p q : Picture) : List String :=
  faults { png with width := some q.w, height := some q.h } (picture p) (picture q) { frames [p] [q] with kernel := k }

/-- A black picture with 3 × 2 pixels in a box of 2 × 1 -/
def boxed (q : Picture) : List String :=
  faults { png with width := some 2, height := some 1 } (picture (plain 3 2 (gray 0))) (picture q)
    { frames [plain 3 2 (gray 0)] [q] with kernel := .average }

-- The side that follows from the other one is 1.5 long, and rounded down.
#guard boxed (plain 1 1 (gray 0)) = []
#guard "the size is right" ∈ boxed (plain 2 1 (gray 0))

-- A flat area stays exactly as it is, whatever its size.
#guard smaller .average (plain 1 512 (gray 255)) (pixel 255) = []
#guard [.average, .lanczos].all fun k => [pixel 254, pixel 0, pixel 0 0, pixel 255 254].all fun q =>
  smaller k (plain 1 512 (gray 255)) q = ["the result has weighted means of the pixels"]

-- Lanczos would give the first pixel more alpha than there is. Its color stays the same.
#guard smaller .lanczos (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 88]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 85]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 120 85]) ≠ []

-- Two points are only for animations with long runs of a color.
def striped : Picture := row [gray 0, gray 255, gray 0, gray 0, gray 255, gray 0]
def animated (k : Kernel) (p : Picture) (v : UInt8) : List String :=
  faults { png with width := some 1 } (movie [frame p, frame p]) (movie [frame (pixel v), frame (pixel v)])
    { frames [p, p] [pixel v, pixel v] with kernel := k, ends := [10, 20] }
#guard animated .average striped 85 = []
#guard animated .two striped 255 = ["the kernel fits to the file"]
#guard animated .two (row [gray 0, gray 0, gray 0, gray 9, gray 9, gray 9]) 5 = []

/- ---- Animations ---- -/

/-- An animation whose screens are given, and a result with whole pictures -/
def played (steps : List Step) (all shown : List Picture) : List String :=
  let ends := (List.range steps.length).map fun i => Int.ofNat (10 * (i + 1))
  faults png (movie steps) (movie (shown.map frame)) { frames all shown with ends }

-- Black in front of black stays black, and errors can't add up.
def layers : List Step := frame (pixel 0) :: List.replicate 255 (frame (pixel 0 1) true)
def always0 : List Picture := pixel 0 :: List.replicate 255 (pixel 0 1)
#guard played layers always0 (List.replicate 256 (pixel 0)) = []
#guard played layers always0 ((List.range 256).map fun i => pixel (.ofNat i)) = ["the result has weighted means of the pixels"]

#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 1, pixel 2] = []
#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 2, pixel 1] ≠ []
#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 1] ≠ []

-- After the second frame, the first one comes back.
def back : List Step := [frame (pixel 0), { frame (pixel 255) with after := .restore }, frame (pixel 9 0) true]
#guard played back [pixel 0, pixel 255, pixel 9 0] [pixel 0, pixel 255, pixel 0] = []

-- Each picture has to lie inside of the screen.
def outside : Step := { frame (pixel 5) with place := ⟨1, 0, 1, 1⟩ }
#guard played [frame (pixel 5), outside] [pixel 5, pixel 5] [pixel 5, pixel 5] = ["the description of the source is complete"]
#guard faults png (movie []) (movie []) {} ≠ []

/-- A result may leave out what stays the same. -/
def held (second : UInt8) : List String :=
  faults (webp 100) (movie [frame (pixel 5), frame (pixel second)]) (movie [frame (pixel 5), frame (pixel 0 0) true])
    { frames [pixel 5, pixel second] [pixel 5, pixel second] with ends := [10, 20] }
#guard held 5 = []
#guard held 6 = ["what stays on the screen doesn't change in the source"]

/-- An animation with these times, whose frames end at these milliseconds -/
def timed (format : Format) (before after : List Rat) (ends : List Int) : List String :=
  let p := pixel 0
  let all := List.replicate before.length p
  let made (times : List Rat) := movie (times.map fun t => frame p false t)
  faults { png with format, quality := 100 } (made before) (made after) { frames all all with ends }

-- Six frames of 1 / 96 s take 62.5 ms.
#guard timed .webp (.replicate 6 (1000 / 96)) [10, 11, 10, 11, 10, 11] [10, 21, 31, 42, 52, 63] = []
#guard timed .webp (.replicate 6 (1000 / 96)) (.replicate 6 10) [10, 20, 30, 40, 50, 60] = ["each frame ends at the nearest millisecond"]
#guard timed .webp [1, 100] [100, 1] [1, 101] = ["each frame has its time"]
-- WebP has 24 bits for a time, and APNG 16 with a unit.
#guard timed .webp [65535000, 1] [16777215, 1] [65535000, 65535001] = []
#guard timed .png [65535000, 1] [16777000, 1] [65535000, 65535001] = []
#guard timed .png [16000000, 1] [16000000, 1] [16000000, 16000001] = []
#guard timed .png [16000000, 1] [16001000, 1] [16000000, 16000001] = ["each frame has its time"]

def repeated (format : Format) (before after : Option Nat) : List String :=
  let m := movie [frame (pixel 0), frame (pixel 0)]
  faults { png with format, quality := 100 } { m with plays := before } { m with plays := after }
    { frames [pixel 0, pixel 0] [pixel 0, pixel 0] with ends := [10, 20] }
#guard repeated .png (some 2000000000) (some 2000000000) = []
#guard repeated .webp (some 65536) (some 65535) = []
#guard repeated .webp none (some 65535) = ["it plays as often"]

/- ---- Photos ---- -/

/-- One square of a photo in which pattern k has this step and level -/
def component (k step : Nat) (level : Int) (across : Nat := 1) : Component :=
  { across, down := 1, steps := (Array.replicate 64 1).set! k step
    squares := plain 1 1 ((Array.replicate 64 0).set! k level) }

def grayPhoto (c : Component) (w h : Nat := 8) (bits : Nat := 8) : Photo := { w, h, bits, space := .gray, components := [c] }

/-- A photo that becomes this gray picture without a reduction, with n × n samples -/
def developed (p : Photo) (n : Nat) (values : Grid UInt8) : List String :=
  let q : Picture := .make p.w p.h fun x y => gray (values.at (x * n / 8) (y * n / 8))
  faults png (still (.photo p)) (picture q) { frames [q] [q] with n, parts := [{ n, samples := values }] }

#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 129) = []
#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 131) = ["each sample is right"]

-- What is lighter than white is white, however strong it is.
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 255) = []
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 0) = ["each sample is right"]
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 255) = []
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 0) = ["each sample is right"]

-- One pixel of a square doesn't look like the mean of all of them.
#guard developed (grayPhoto (component 1 1 640) 1 1) 8 (plain 1 1 239) = []
#guard developed (grayPhoto (component 1 1 640) 1 1) 1 (plain 1 1 128) = ["there is at least one sample for each pixel"]

-- A photo has no alpha.
#guard faults png (still (.photo (grayPhoto (component 0 1 0)))) (picture (plain 8 8 (gray 128 252)))
  { frames [plain 8 8 (gray 128 252)] [plain 8 8 (gray 128 252)] with parts := [{ samples := plain 8 8 128 }] } =
  ["the frames have the pixels of the file"]

/-- 2 × 2 pixels of a photo with one level of 1, which a lossy result may leave out if it's
    small, and if it comes from a scan of its own -/
def withoutBit (step : Nat) (refined : Bool) : List String :=
  let c := { component 1 step 1 with refined := (Array.replicate 64 false).set! 1 refined }
  let q := plain 2 2 (gray 128)
  let y := plain 16 16 (126 : UInt8)
  let video : Video := {
    w := 2, h := 2, y := plain 2 2 126, u := plain 1 1 128, v := plain 1 1 128, alpha := none, simple := false, sharpness := 0
    macroblocks := plain 1 1 {
      steps := stepsOf 80, smoothing := filterOf 80, plain := true, second := some (.replicate 16 0)
      predictions := .replicate 16 (.replicate 16 126) ++ .replicate 8 (.replicate 16 128), levels := .replicate 24 (.replicate 16 0) } }
  faults { webp 80 with width := some 2 } (still (.photo (grayPhoto c))) (still (.video video))
    { frames [q] [q] with n := 2, parts := [{ n := 2, coarse := true, samples := plain 2 2 128 }], targets := [[y, plain 8 8 128, plain 8 8 128]] }
#guard withoutBit 11 true = []
#guard withoutBit 12 true ≠ []
#guard withoutBit 11 false ≠ []

/- ---- Lossy WebP ---- -/

instance : Inhabited (Grid UInt8) := ⟨plain 0 0 0⟩

/-- A macroblock whose samples are what these numbers say, without any pattern -/
def flat (quality : Nat) (y u v : Nat) : Macroblock :=
  let square (n : Nat) : Array Nat := .replicate 16 n
  { steps := stepsOf quality, smoothing := filterOf quality, plain := true, second := some (.replicate 16 0)
    predictions := .replicate 16 (square y) ++ .replicate 4 (square u) ++ .replicate 4 (square v)
    levels := .replicate 24 (.replicate 16 0) }

/-- A picture that becomes these macroblocks, which show `shown` -/
def coded (quality : Nat) (p : Picture) (blocks : List Macroblock) (targets : List (Grid UInt8)) (shown : List (Grid UInt8) := targets) :
    List String :=
  let part (plane : Grid UInt8) (w h : Nat) : Grid UInt8 := .make w h plane.at
  let video : Video := {
    w := p.w, h := p.h, y := part shown[0]! p.w p.h
    u := part shown[1]! ((p.w + 1) / 2) ((p.h + 1) / 2), v := part shown[2]! ((p.w + 1) / 2) ((p.h + 1) / 2)
    alpha := if p.values.all (·.a = 255) then none else some (p.map (·.a))
    macroblocks := .make blocks.length 1 fun x _ => blocks[x]!, simple := false, sharpness := 0 }
  faults (webp quality) (picture p) (still (.video video)) { frames [p] [p] with targets := [targets] }

def planes (y u v : UInt8) (blocks : Nat := 1) : List (Grid UInt8) :=
  [plain (16 * blocks) 16 y, plain (8 * blocks) 8 u, plain (8 * blocks) 8 v]

-- The brightness of this color is 127.45, so the levels have to stand for 127. That is one
-- less than the prediction, or a strength of 64 in the second transform, whose step is 40.
def olive : Picture := plain 1 1 ⟨130, 130, 128, 255⟩
def darker (level : Int) : Macroblock := { flat 80 128 128 128 with second := some ((Array.replicate 16 0).set! 0 level) }
#guard coded 80 olive [darker (-1)] (planes 127 127 128) (planes 127 128 128) = []
#guard coded 80 olive [darker (-2)] (planes 127 127 128) (planes 127 128 128) = []
#guard coded 80 olive [darker 0] (planes 127 127 128) (planes 128 128 128) = ["each level is right"]
#guard coded 80 olive [darker 0] (planes 128 127 128) (planes 128 128 128) = ["its planes stand for the pixels"]
#guard coded 80 olive [{ darker (-1) with steps := stepsOf 81 }] (planes 127 127 128) = ["the steps are those of the quality"]
#guard coded 100 olive [flat 100 127 127 128] (planes 127 127 128) = ["only lower qualities have losses"]

/-- Two macroblocks. The left one is transparent, or not. Its neighbour uses its colors for
    pixels at the edge, so they matter in any case. -/
def besides (hidden : Bool) (left : Macroblock) (u : UInt8) : List String :=
  let p : Picture := .make 32 16 fun x _ => gray 130 (if hidden && x < 16 then 0 else 255)
  let shown (value : UInt8) : Grid UInt8 := .make 16 8 fun x _ => if x < 8 then value else 128
  coded 99 p [left, flat 99 128 128 128] (planes 128 128 128 2) [plain 32 16 128, shown u, shown 128]

def tinted : Macroblock :=
  { flat 99 128 128 128 with levels := (List.range 24).toArray.map fun i => (Array.replicate 16 (0 : Int)).set! 0 (if 16 ≤ i && i < 20 then 252 else 0) }
#guard besides true (flat 99 128 128 128) 128 = []
#guard besides true tinted 254 = ["each level is right"]
#guard besides false tinted 254 = ["each level is right"]
#guard besides true { flat 99 128 128 128 with smoothing := 9 } 128 = ["the edges are smoothed as usual for these steps"]

/-- Every level of this square was once allowed, but in sum they are too far away. -/
def far : List String :=
  let y := #[17, 17, 234, 16, 17, 232, 16, 233, 19, 234, 235, 16, 233, 17, 233, 18]
  let shown := #[15, 18, 237, 16, 16, 233, 18, 234, 19, 236, 233, 20, 233, 17, 232, 16]
  let square : Array Int := #[-32, -15, -82, 35, -35, -58, -7, -45, -28, 27, 26, 136, -13, 8, -85, 57]
  let p : Picture := .make 4 4 fun x j => gray (.ofNat ((y[4 * j + x]! - 16) * 255 / 219))
  let whole (values : Array Nat) : Grid UInt8 := .make 16 16 fun i j => .ofNat values[4 * min j 3 + min i 3]!
  let block := flat 99 128 128 128
  coded 99 p [{ block with plain := false, second := none, levels := block.levels.set! 0 square }]
    [whole y, plain 8 8 128, plain 8 8 128] [whole shown, plain 8 8 128, plain 8 8 128]
#guard far.contains "each level is right"

/- ---- JPEG ---- -/

/-- Red above blue. A plane of colors with half the size has one row of means here. -/
def redBlue (color2 color3 : Nat) (levels : Int × Int) : List String :=
  let p : Picture := .make 1 2 fun _ y => if y = 0 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 255⟩
  let component (color : Bool) (level : Array Int) : Component :=
    let n := if color then 1 else 2
    { across := n, down := n, steps := jpegSteps 50 color
      squares := plain 1 1 (.ofFn fun k : Fin 64 => if k.val % 8 = 0 then level.getD (k.val / 8) 0 else 0) }
  let photo : Photo := { w := 1, h := 2, space := .ycc, baseline := true, components :=
    [component false #[-47, 5, 4, 4, 3, 2, 1, 0], component true #[levels.1], component true #[levels.2]] }
  let colors (first rest : UInt8) : Grid UInt8 := .make 8 8 fun _ y => if y = 0 then first else rest
  faults { webp 50 with format := .baseline } (picture p) (still (.photo photo))
    { frames [p] [p] with targets := [[.make 8 8 fun _ y => if y = 0 then 76 else 29, colors 170 (.ofNat color2), colors 181 (.ofNat color3)]] }

#guard redBlue 170 181 (20, 25) = []
-- The last row of colors goes on, not the last row of pixels.
#guard redBlue 255 107 (20, 25) = ["its planes stand for the pixels", "each level is right"]

end Kotsubu.Spec.Examples
