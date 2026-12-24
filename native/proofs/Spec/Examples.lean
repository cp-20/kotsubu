import Spec.Contract

/-! # Right and wrong results

Each example has a source, a result and the pictures between. `faults` lists the claims
that are false, so nothing is left for a right result. The wrong results come from reviews:
earlier versions of the contract accepted most of them.

There are no real files here. The movies are what a reader would find in them. -/

namespace Kotsubu.Spec.Examples

/- ---- Tools ---- -/

def plain (w h : Nat) (v : α) : Grid α := .make w h fun _ _ => v
def gray (v : UInt8) (a : UInt8 := 255) : Color := ⟨v, v, v, a⟩
def pixel (v : UInt8) (a : UInt8 := 255) : Picture := plain 1 1 (gray v a)
instance : Inhabited (Grid UInt8) := ⟨plain 0 0 0⟩
def row (values : List Color) : Picture := .make values.length 1 fun x _ => values[x]!
def column (values : List Color) : Picture := .make 1 values.length fun _ y => values[y]!

def frame (p : Picture) (front : Bool := false) (time : Rat := 10) : Step :=
  { place := ⟨0, 0, p.w, p.h⟩, image := .pixels (p.map Color.light), front, time }

/-- A picture of the size of the first step, with these steps -/
def movie (steps : List Step) (kind : Kind := .png) : Movie :=
  let place := (steps.headD (frame (pixel 0))).place
  { kind, animated := steps.length > 1, w := place.w, h := place.h, steps }

def still (image : Image) (kind : Kind := .png) : Movie :=
  let (w, h) := image.size
  { kind, w, h, steps := [{ place := ⟨0, 0, w, h⟩, image, time := 0 }] }

def picture (p : Picture) : Movie := movie [frame p]

/-- Another program that only accepts AVIF files whose colors are at most 9 levels off -/
def other : Trusted where
  read _ := .error (.undefined "AVIF")
  close _ := Grid.both fun a b => distance a.r.toNat b.r.toNat ≤ 9

/-- What a program should say about a file with this movie -/
def stated (m : Movie) : Result :=
  { file := .empty, format := m.kind.name, contentType := m.kind.type, w := m.w, h := m.h, frames := m.steps.length }

/-- The names of all false claims, if the result says this -/
def faultsOf (job : Job) (source target : Movie) (b : Between) (r : Result) : List String :=
  ((claims other job source target b r).filter (!·.2)).map (·.1)

/-- The names of all false claims for a file with the right format -/
def faults (job : Job) (source target : Movie) (b : Between) : List String :=
  let target := { target with kind := job.format.kind }
  faultsOf job source target b (stated target)

def png : Job := { file := .empty, format := .png }
def webp (quality : Nat) : Job := { file := .empty, quality }

/-- The pictures between if every frame is a whole picture -/
def frames (all reduced : List Picture) : Between :=
  { frames := all, reduced := reduced.map .pixels }

/-- The weights that a program has for this kernel, whose sum is `one`. Each sum of the first
    ones gets rounded. -/
def rounded (k : Kernel) (a : Axis) (one : Nat) : List Weights :=
  (List.range a.pixels).map fun i =>
    let shares := (List.range a.samples).map (k.share a i)
    let sums := (sums shares).map fun s => (one * s / total shares + 1 / 2).floor
    { first := 0, values := (sums.zip (0 :: sums)).map fun (sum, before) => sum - before }

/-- The weights for a picture that becomes smaller -/
def weights (k : Kernel) (p q : Picture) (one : Nat := 254) : List Reduction :=
  let axis (samples pixels : Nat) : Axis := { samples, step := samples / pixels, pixels }
  let rows := if k = .lanczos then 2 ^ 14 else one
  [{ kernel := k, across := rounded k (axis p.w q.w) (2 ^ 14), down := rounded k (axis p.h q.h) rows }]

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

/-- A pixel with 16 bits for each number -/
def deep (v a : Nat) (q : Picture) : List String :=
  let light (n : Nat) : Rat := n * 255 / 65535
  let p : Grid Light := plain 1 1 (Light.fade (.solid (light v) (light v) (light v)) (light a))
  faults png (still (.pixels p)) (picture q) (frames [q] [q])

-- 32896 is 128 · 257. In the middle between two of these numbers, the level changes.
#guard deep 32896 65535 (pixel 128) = [] && deep 33024 65535 (pixel 128) = [] && deep 33025 65535 (pixel 129) = []
#guard deep 33025 65535 (pixel 128) = ["the frames have the pixels of the file"]
#guard deep 65535 129 (pixel 255 1) = [] && deep 65535 128 (pixel 255 1) = ["the frames have the pixels of the file"]

/- ---- Smaller pictures ---- -/

def smaller (k : Kernel) (p q : Picture) : List String :=
  faults { png with width := some q.w, height := some q.h } (picture p) (picture q)
    { frames [p] [q] with reductions := weights k p q }

/-- A black picture with 3 × 2 pixels in a box of 2 × 1 -/
def boxed (q : Picture) : List String :=
  let p := plain 3 2 (gray 0)
  faults { png with width := some 2, height := some 1 } (picture p) (picture q)
    { frames [p] [q] with reductions := weights .average p q }

-- The side that follows from the other one is 1.5 long, and rounded down.
#guard boxed (plain 1 1 (gray 0)) = []
#guard "the size is right" ∈ boxed (plain 2 1 (gray 0))

-- A flat area stays exactly as it is, whatever its size.
#guard smaller .average (column (.replicate 60 (gray 255))) (pixel 255) = []
#guard [.average, .lanczos].all fun k => [pixel 254, pixel 0, pixel 0 0, pixel 255 254].all fun q =>
  smaller k (column (.replicate 60 (gray 255))) q = ["the result has weighted means of the pixels"]

-- Lanczos would give the first pixel more alpha than there is. Its color stays the same.
#guard smaller .lanczos (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 88]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 85]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 120 85]) ≠ []

-- Black and transparent rows in turn make black with half of the alpha, and nothing else.
def fence : Picture := column ((List.range 100).map fun y => gray 0 (if y % 2 = 0 then 255 else 0))
#guard smaller .average fence (pixel 0 128) = []
#guard [pixel 255 128, pixel 0 0, pixel 1 128, pixel 0 126, pixel 0 255].all fun q => smaller .average fence q ≠ []

-- A transparent pixel can't change others which it doesn't touch, and nothing can't become something.
#guard smaller .average (column [gray 255 0, gray 255 0]) (pixel 0 1) ≠ []
#guard smaller .average (column [gray 255 1, gray 255 1]) (pixel 0 0) ≠ []
#guard smaller .average (column [gray 99 254, gray 99 254]) (pixel 99 254) = []
#guard smaller .average (column [gray 99 254, gray 99 254]) (pixel 98 253) ≠ []
#guard smaller .average (row [gray 0, gray 0, gray 255, gray 255 0]) (row [gray 0, gray 255 128]) = []
#guard smaller .average (row [gray 0, gray 0, gray 255, gray 255 0]) (row [gray 1 254, gray 255 128]) ≠ []

-- With alpha 1, there are only two levels of light. So the color isn't precise, but alpha is.
def faint : Picture := column (.replicate 7 (gray 4 1))
#guard smaller .lanczos faint (pixel 4 1) = [] && smaller .lanczos faint (pixel 6 1) = []
#guard smaller .lanczos faint (pixel 40 1) ≠ [] && smaller .lanczos faint (pixel 4 2) ≠ []

-- Whole numbers can't be closer to the kernel than this. Row 25 of 131 covers 100, 131 and 27
-- parts of three rows from 258.
def tall : Axis := { samples := 258, step := 258 / 131, pixels := 131 }
#guard [Kernel.average, .two].all fun k => Weights.right ⟨49, [98, 129, 27]⟩ k tall 25 128
#guard !Weights.right ⟨49, [99, 129, 26]⟩ .average tall 25 128
#guard !Weights.right ⟨49, [98, 129, 27]⟩ .average tall 26 128
#guard !Weights.right ⟨49, [2, 2, 1]⟩ .average tall 25 128

/- ---- Kernels of animations ---- -/

/-- Two frames of a file of this kind, reduced to a single pixel each -/
def reduced (kind : Kind) (k : Kernel) (p₁ p₂ : Picture) (v₁ v₂ : Color) : List String :=
  let q (c : Color) : Picture := plain 1 1 c
  faults { png with width := some 1, height := some 1 } (movie [frame p₁, frame p₂] kind) (movie [frame (q v₁), frame (q v₂)])
    { frames [p₁, p₂] [q v₁, q v₂] with reductions := weights k p₁ (q v₁), ends := [10, 20] }

def striped : Picture := row [gray 0, gray 255, gray 0, gray 0, gray 255, gray 0]
#guard reduced .png .average striped striped (gray 85) (gray 85) = []
#guard reduced .png .two striped striped (gray 255) (gray 255) = ["the kernel fits to the file"]

-- Two points are for GIF files with long runs of a color in their first frame. The colors of
-- transparent pixels don't matter.
def calm (hidden : Bool) : Picture := .make 101 1 fun x _ => gray (if hidden then .ofNat x else 0) 0
def dots : Picture := .make 101 1 fun x _ => gray (if x = 25 || x = 75 then 255 else 0)
#guard [false, true].all fun hidden => reduced .gif .two (calm hidden) dots (gray 0 0) (gray 255) = []
#guard reduced .png .two (calm false) dots (gray 0 0) (gray 255) = ["the kernel fits to the file"]
#guard reduced .png .average (calm false) dots (gray 0 0) (gray 5) = []
#guard reduced .gif .average (calm false) dots (gray 0 0) (gray 5) = ["the kernel fits to the file"]

-- They are also for all animations with more than 64 rows for a new one, and Lanczos never is.
def band (h : Nat) : Picture := .make 1 h fun _ y => gray (if 20 ≤ y && y < 45 then 255 else 0)
#guard reduced .png .two (band 65) (band 65) (gray 0) (gray 0) = []
#guard reduced .png .average (band 65) (band 65) (gray 98) (gray 98) = ["the kernel fits to the file"]
#guard reduced .png .average (band 64) (band 64) (gray 100) (gray 100) = []
#guard "the kernel fits to the file" ∈ reduced .png .lanczos (band 65) (band 65) (gray 111) (gray 111)

/- ---- Animations ---- -/

/-- An animation whose screens are given, and a result with whole pictures -/
def played (steps : List Step) (all shown : List Picture) : List String :=
  let ends := (List.range steps.length).map fun i => 10 * (i + 1)
  faults png (movie steps) (movie (shown.map frame)) { frames all shown with ends }

-- Black in front of black stays black, and errors can't add up.
def layers : List Step := frame (pixel 0) :: List.replicate 255 (frame (pixel 0 1) true)
def always0 : List Picture := pixel 0 :: List.replicate 255 (pixel 0 1)
#guard played layers always0 (List.replicate 256 (pixel 0)) = []
#guard played layers always0 ((List.range 256).map fun i => pixel (.ofNat i)) = ["the result has weighted means of the pixels"]

-- White with less than half a level of alpha is nothing, however often it's there.
def veils : List Step :=
  let veil : Rat := 128 / 257
  frame (pixel 0) :: List.replicate 128 { frame (pixel 255 1) true with image := .pixels (plain 1 1 ⟨veil, veil, veil, veil⟩) }
#guard played veils (pixel 0 :: List.replicate 128 (pixel 255 0)) (List.replicate 129 (pixel 0)) = []
#guard played veils (pixel 0 :: List.replicate 128 (pixel 255 1)) ((List.range 129).map fun i => pixel (.ofNat i)) =
  ["the frames have the pixels of the file"]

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
def timed (format : Format) (before : List Rat) (ends : List Nat) (after : List Rat) : List String :=
  let p := pixel 0
  let all := List.replicate before.length p
  let made (times : List Rat) := movie (times.map fun t => frame p false t)
  faults { png with format, quality := 100 } (made before) (made after) { frames all all with ends }

-- Six frames of 1 / 96 s take 62.5 ms.
#guard timed .webp (.replicate 6 (1000 / 96)) [10, 21, 31, 42, 52, 63] [10, 11, 10, 11, 10, 11] = []
#guard timed .webp (.replicate 6 (1000 / 96)) [10, 20, 30, 40, 50, 60] (.replicate 6 10) = ["each frame ends at the nearest millisecond"]
#guard timed .webp [1, 100] [1, 101] [100, 1] = ["each frame has its time"]
-- No frame ends before the last one.
#guard timed .avif [1 / 2, 0] [1, 1] [1, 1] = []
#guard timed .avif [1 / 2, 0] [1, 0] [1, 1] = ["each frame ends at the nearest millisecond"]
-- WebP has 24 bits for a time, and APNG 16 with a unit.
#guard timed .webp [65535000, 1] [65535000, 65535001] [16777215, 1] = []
#guard timed .png [65535000, 1] [65535000, 65535001] [16777000, 1] = []
#guard timed .png [65535000, 1] [65535000, 65535001] [16777500, 1] = ["each frame has its time"]
#guard timed .png [16000000, 1] [16000000, 16000001] [16000000, 1] = []
#guard timed .png [16000000, 1] [16000000, 16000001] [16000500, 1] = ["each frame has its time"]
#guard timed .png [70000, 70000] [70000, 140000] [70005, 69995] = ["each frame has its time"]

def repeated (format : Format) (before after : Option Nat) : List String :=
  let m := movie [frame (pixel 0), frame (pixel 0)]
  faults { png with format, quality := 100 } { m with plays := before } { m with plays := after }
    { frames [pixel 0, pixel 0] [pixel 0, pixel 0] with ends := [10, 20] }
#guard repeated .png (some 2000000000) (some 2000000000) = []
#guard repeated .webp (some 65536) (some 65535) = []
#guard repeated .webp none (some 65535) = ["it plays as often"]

/- ---- The form of a result ---- -/

/-- A white picture, and a white result with something else -/
def white (job : Job) (change : Movie → Movie) (say : Result → Result := id) (size : Nat × Nat := (1, 1)) : List String :=
  let p := plain size.1 size.2 (gray 255)
  let target := change { picture p with kind := job.format.kind }
  faultsOf job (picture p) target (frames [p] [p]) (say (stated target))

#guard white png id = []
-- The file and the stated format have to be the right ones.
#guard white png ({ · with kind := .gif }) = ["the format is the one that was asked for"]
#guard white { png with format := .avif } ({ · with kind := .heic }) = ["the format is the one that was asked for"]
#guard white png id ({ · with format := "gif" }) = ["the format is the one that was asked for"]
#guard white png id ({ · with contentType := "image/jpeg" }) = ["the format is the one that was asked for"]
#guard "the file has this size and number of frames" ∈ white png id ({ · with h := 9999 })
#guard "the file has this size and number of frames" ∈ white png id ({ · with frames := 0 })
#guard white { png with format := .avif, lite := true } id = ["the entry can write the format"]
-- A program for still pictures would show something else.
#guard white png ({ · with cover := true }) = ["only animations say that they move"]
#guard white png ({ · with animated := true }) = ["only animations say that they move"]
#guard white png ({ · with orientation := 3 }) = ["the picture isn't turned any more"]
-- A picture can be too large.
#guard white png id (size := (8193, 1)) = ["the result isn't too large", "the source isn't too large"]

/-- A damaged source can have any result, but only with the right form. -/
def recovered (job : Job) (target : Movie) : List String :=
  ((formClaims job target (stated target)).filter (!·.2)).map (·.1)
#guard recovered { png with width := some 2 } (picture (plain 2 2 (gray 0))) = []
#guard recovered { png with width := some 1 } (picture (plain 2 2 (gray 0))) = ["the result isn't larger than the box"]
#guard recovered (webp 90) (picture (pixel 0)) = ["the format is the one that was asked for"]

/- ---- Photos ---- -/

/-- One square of a photo in which pattern k has this step and level -/
def component (k step : Nat) (level : Int) (across : Nat := 1) : Component :=
  { across, down := 1, steps := (Array.replicate 64 1).set! k step
    squares := plain 1 1 ((Array.replicate 64 0).set! k level) }

def grayPhoto (c : Component) (w h : Nat := 8) (bits : Nat := 8) : Photo := { w, h, bits, space := .gray, components := [c] }

/-- A photo that becomes this gray picture without a reduction, with n × n samples -/
def developed (p : Photo) (n : Nat) (values : Grid UInt8) : List String :=
  let q : Picture := .make p.w p.h fun x y => gray (values.at (x * n / 8) (y * n / 8))
  faults png (still (.photo p) .jpeg) (picture q) { frames [q] [q] with n, parts := [{ n, samples := values }] }

#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 129) = []
#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 131) = ["each sample is right"]

-- What is lighter than white is white, however strong it is.
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 255) = []
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 0) = ["each sample is right"]
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 255) = []
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 0) = ["each sample is right"]

-- A level has 11 bits with its sign, or 15 if samples have 12.
#guard [(1023, 8), (-1024, 8), (16383, 12), (-16384, 12)].all fun (level, bits) => (grayPhoto (component 0 1 level) 8 8 bits).sound
#guard [(1024, 8), (-1025, 8), (16384, 12), (-16385, 12)].all fun (level, bits) => !(grayPhoto (component 0 1 level) 8 8 bits).sound

-- One pixel of a square doesn't look like the mean of all of them.
#guard developed (grayPhoto (component 1 1 640) 1 1) 8 (plain 1 1 239) = []
#guard "there is at least one sample for each pixel" ∈ developed (grayPhoto (component 1 1 640) 1 1) 1 (plain 1 1 128)

-- A photo has no alpha.
#guard faults png (still (.photo (grayPhoto (component 0 1 0))) .jpeg) (picture (plain 8 8 (gray 128 252)))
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
  faults { webp 80 with width := some 2 } (still (.photo (grayPhoto c)) .jpeg) (still (.video video))
    { frames [q] [q] with n := 2, parts := [{ n := 2, coarse := true, samples := plain 2 2 128 }], targets := [[y, plain 8 8 128, plain 8 8 128]] }
#guard withoutBit 11 true = []
#guard withoutBit 12 true ≠ []
#guard withoutBit 11 false ≠ []

/- ---- The planes of a photo ---- -/

/-- 4 × 2 pixels whose planes are reduced on their own, by half, and turned -/
def planesOf (orientation : Nat) (y u : List Nat) (format : Format := .webp) (source : Kind := .jpeg) (quality := 80) : List String :=
  -- Brightness goes from 0 to 210 in steps of 30, and one color from 28 to 228.
  let brightness : Grid UInt8 := .make 4 2 fun x y => .ofNat (30 * (4 * y + x))
  let color : Grid UInt8 := .make 4 2 fun x _ => .ofNat (28 + 200 * x / 3)
  let c (samples : Grid UInt8) : Component :=
    -- One square with a level for each pattern makes any samples, at least almost.
    { across := 1, down := 1, steps := .replicate 64 1
      squares := plain 1 1 (.ofFn fun k : Fin 64 =>
        (dot cosines[k.val]! (.ofFn fun i : Fin 64 => (samples.nearest (i % 8) (i / 8)).toNat - 128) + 1 / 2).floor) }
  let photo : Photo := { w := 4, h := 2, space := .ycc, components := [c brightness, c color, c (plain 4 2 128)] }
  -- The colors of a WebP file already have half the size.
  let video : Video := { w := 4, h := 2, y := brightness, u := .make 2 1 fun x _ => color.at (3 * x) 0, v := plain 2 1 128
                         alpha := none, macroblocks := plain 1 1 default, simple := false, sharpness := 0 }
  let (w, h) := if orientation < 5 then (2, 1) else (1, 2)
  let job : Job := { webp quality with width := some w, format }
  let half := if job.halvesColors then 2 else 1
  let small : List (Grid UInt8) := [.make w h fun i j => .ofNat y[j * w + i]!,
    .make (2 / half) 1 fun i _ => .ofNat u[i]!, plain (2 / half) 1 128]
  let movie := { still (if source = .webp then .video video else .photo photo) source with orientation }
  let parts : List Part := if source = .webp then [] else [{ samples := brightness }, { samples := color }, { samples := plain 4 2 128 }]
  let axis (per : Nat) (mirrored : Bool) (samples pixels : Nat) := planeAxis per mirrored samples samples pixels
  let reductions := ((movie.planes parts).zip [1, half, half]).map fun (plane, per) =>
    { kernel := .lanczos
      across := rounded .lanczos (axis per ([2, 3, 7, 8].contains orientation) plane.samples.w 2) (2 ^ 14)
      down := rounded .lanczos (axis per ([3, 4, 6, 7].contains orientation) plane.samples.h 1) (2 ^ 14) : Reduction }
  let b : Between := { parts, reductions, reduced := [.planes small[0]! small[1]! small[2]!] }
  let claims := (if source = .webp then [] else photo.claims job.lossy b) ++ reductionClaims job movie w h b
  (claims.filter (!·.2)).map (·.1)

-- The first two columns are darker, and the second row is brighter by 120.
#guard planesOf 1 [81, 131] [128] = []
#guard planesOf 2 [131, 81] [128] = []
#guard planesOf 1 [131, 81] [128] = ["the result has weighted means of the pixels"]
#guard planesOf 6 [81, 131] [128] = []
#guard planesOf 8 [131, 81] [128] = []
-- The range of brightness only changes if the formats differ.
#guard planesOf 1 [76, 134] [128] .jpeg .jpeg = []
#guard planesOf 1 [76, 134] [128] .webp .webp = []
#guard planesOf 1 [70, 137] [128] .jpeg .webp = []
#guard planesOf 1 [76, 134] [128] .jpeg .webp = ["the result has weighted means of the pixels"]
-- JPEG files of high quality have colors at full size. This WebP file has two values for them.
#guard planesOf 1 [70, 137] [14, 242] .jpeg .webp 95 = []
-- AVIF files have other numbers for brightness and colors.
#guard planesOf 1 [76, 134] [128] .avif .jpeg = ["only lossy WebP and JPEG files take the planes of a photo"]

/- ---- Lossy WebP ---- -/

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

/-- A picture that becomes a JPEG file with these levels in the first column of its brightness, and
    only mean colors. `targets` are the planes for which they stand. -/
def printedAs (quality : Nat) (p : Picture) (brightness : Array Int) (colors : Int × Int) (targets : List (Grid UInt8)) : List String :=
  let n := if quality < 90 then 2 else 1
  let component (factor : Nat) (color : Bool) (level : Array Int) : Component :=
    { across := factor, down := factor, steps := jpegSteps quality color
      squares := plain 1 1 (.ofFn fun k : Fin 64 => if k.val % 8 = 0 then level.getD (k.val / 8) 0 else 0) }
  let photo : Photo := { w := p.w, h := p.h, space := .ycc, baseline := true, components :=
    [component n false brightness, component 1 true #[colors.1], component 1 true #[colors.2]] }
  faults { webp quality with format := .baseline } (picture p) (still (.photo photo)) { frames [p] [p] with targets := [targets] }

/-- Red above blue. A plane of colors with half the size has one row of means here. -/
def redBlue (color2 color3 : Nat) : List String :=
  let p : Picture := .make 1 2 fun _ y => if y = 0 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 255⟩
  let colors (first rest : UInt8) : Grid UInt8 := .make 8 8 fun _ y => if y = 0 then first else rest
  printedAs 50 p #[-47, 5, 4, 4, 3, 2, 1, 0] (20, 25)
    [.make 8 8 fun _ y => if y = 0 then 76 else 29, colors 170 (.ofNat color2), colors 181 (.ofNat color3)]

#guard redBlue 170 181 = []
-- The last row of colors goes on, not the last row of pixels.
#guard redBlue 255 107 = ["its planes stand for the pixels", "each level is right"]

-- Behind a transparent pixel, there is exactly white. A gray one with alpha 128 is 154.75 in
-- front of it, which becomes 155 before anything else.
#guard printedAs 100 (pixel 0 0) #[1016] (0, 0) [plain 8 8 255, plain 8 8 128, plain 8 8 128] = []
#guard printedAs 100 (pixel 0 0) #[1008] (-8, -8) [plain 8 8 254, plain 8 8 127, plain 8 8 127] = ["its planes stand for the pixels"]
#guard printedAs 100 (pixel 55 128) #[216] (0, 0) [plain 8 8 155, plain 8 8 128, plain 8 8 128] = []
#guard printedAs 100 (pixel 55 128) #[208] (0, 0) [plain 8 8 154, plain 8 8 128, plain 8 8 128] = ["its planes stand for the pixels"]

/- ---- AVIF ---- -/

/-- An AVIF file for one pixel. What is in it comes from another program. -/
def avif (quality : Nat) (p q : Picture) : List String :=
  faults { png with format := .avif, quality } (picture p) (picture q) (frames [p] [p])

#guard avif 100 (pixel 7) (pixel 7) = []
#guard avif 100 (pixel 0) (pixel 255) = ["a lossless result has exactly the reduced pixels"]
#guard avif 100 (pixel 0) (pixel 0 0) = ["a lossless result has exactly the reduced pixels"]
#guard avif 80 (pixel 7) (pixel 9) = []
#guard avif 80 (pixel 0) (pixel 255) = ["the loss is fine for this quality"]
#guard avif 80 (pixel 7) (pixel 7 254) = ["a lossy result keeps alpha"]

end Kotsubu.Spec.Examples
