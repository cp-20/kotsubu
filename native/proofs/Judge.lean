import Std.Data.HashMap
import Spec.Contract

/-! # Is a result right?

    lake exe judge JOB...

A JOB is a file with five lines:

1. the name of the source
2. the name of the result
3. the names of files with the pictures between, one for each way that is possible
4. FORMAT QUALITY WIDTH HEIGHT, with 0 for a side without a limit
5. FORMAT TYPE WIDTH HEIGHT FRAMES, as `convert()` said it

The result is right if one of these ways makes all claims true. Otherwise, this prints the
false claims for the way that has the fewest. A test makes the files
(native/test/readers/judge.mjs).

    lake exe judge --values FILE...

writes FILE.values for each of these JPEG and WebP files. It has a number for the kind (0: without losses, 1: WebP, 2: JPEG),
whether 2 × 2 pixels share a color, the width and the height, each with 4 bytes, and then the samples of brightness, blue and
red, and of alpha if there is some. For an animation (3), the number of screens is in the second place, and red, green and blue of each pixel follow for
all of them, as multiples of 2^-16. So whoever looks for a way to compare a file with its source gets the same values as this program.

    lake exe judge --planes WIDTH HEIGHT SHARED FILE

writes FILE.WIDTH.HEIGHT.SHARED.planes: red, green and blue of each pixel if the planes of this file are made smaller (LossPlanes.lean), and then
blue and red of each 2 × 2 pixels if these share a color, also as multiples of 2^-16. SHARED is 1 if the result has a color for 2 × 2 pixels, or 0. The file is empty if there are no such planes. -/

open Kotsubu.Spec

/- ---- The pictures between ---- -/

/-- Reading a file from its start to its end -/
abbrev Input := StateT Nat Read

/-- A number with n bytes -/
def number (f : File) (n : Nat := 4) : Input Nat := do
  let i ← get
  set (i + n)
  little f i n

/-- One of these values. A program can't have any other. -/
def choice (f : File) (values : List α) : Input α := do
  match values[← number f]? with
  | some value => return value
  | none => throw (.damaged "each number in the evidence has a meaning")

/-- The next n bytes -/
def block (f : File) (n : Nat) : Input File := do
  let i ← get
  set (i + n)
  part f i n

/-- One byte for each value -/
def values (f : File) (w h : Nat) : Input (Grid UInt8) := do
  let found ← block f (w * h)
  return .make w h fun x y => found.get! (y * w + x)

/-- Two bytes for each value, with the lower one first -/
def samples (f : File) : Input (Grid Nat) := do
  let w ← number f
  let h ← number f
  let found ← block f (2 * w * h)
  return .make w h fun x y =>
    let i := 2 * (y * w + x)
    (found.get! i).toNat + 256 * (found.get! (i + 1)).toNat

def picture (f : File) : Input Picture := do
  let w ← number f
  let h ← number f
  let all ← values f (4 * w) h
  return .make w h fun x y => ⟨all.at (4 * x) y, all.at (4 * x + 1) y, all.at (4 * x + 2) y, all.at (4 * x + 3) y⟩

/-- A list, whose length comes first -/
def several (f : File) (one : Input α) : Input (List α) := do (List.range (← number f)).mapM fun _ => one

/-- A weight, which can be negative -/
def weight (f : File) : Input Int := do
  let n ← number f
  return if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

def weights (f : File) : Input Weights := do return { first := ← number f, values := ← several f (weight f) }

/-- How to compare a file with losses with its source (`Loss.Choice`), or a screen of an animation. All values that differ from those of the file are
    multiples of 2^-16. -/
structure Found where
  tie : Loss.Tie
  ways : Grid Loss.Way
  /-- Compare the color of each pixel, also if the file shares them -/
  apart : Bool
  /-- The plane, the place in it and the value -/
  changes : List (Nat × Nat × Rat)
  /-- The plane, the column and the row of a square, and its errors behind the edge. With another alpha, there are three planes for each ground
      (`Loss.rightFor`). -/
  behind : List ((Nat × Nat × Nat) × Array Rat)

def fraction (f : File) : Input Rat := do return mkRat (← weight f) (2 ^ 16)

def found (f : File) : Input Found := do
  let tie ← choice f [.stronger, .mean, .light]
  let (w, h) := (← number f, ← number f)
  let ways ← block f (w * h)
  return {
    tie, ways := .make w h fun x y => match ways.get! (y * w + x) with | 0 => .own | 1 => .mean | _ => .strong
    apart := ← choice f [false, true]
    changes := ← several f do return (← number f, ← number f, ← fraction f)
    behind := ← several f do return ((← number f, ← number f, ← number f), (← several f (fraction f)).toArray) }

/-- The same for this file. A sample of a JPEG file may only stand for others because it was cut off. In all other files, other
    values may show the same screen. -/
def Found.choice (found : Found) (file : Image) : Loss.Choice :=
  let change (v : Loss.Values) : Loss.Values :=
    let all : Std.HashMap (Nat × Nat) Rat := .ofList (found.changes.map fun (plane, i, value) => ((plane, i), value))
    let at' (plane i : Nat) (old : Rat) : Rat := (all[(plane, i)]?).getD old
    { v with
      y := .make v.y.w v.y.h fun x y => at' 0 (y * v.y.w + x) (v.y.at x y)
      tints := .make v.tints.w v.tints.h fun x y =>
        let (i, (blue, red)) := (y * v.tints.w + x, v.tints.at x y)
        (at' 1 i blue, at' 2 i red) }
  let apart (v : Loss.Values) := if found.apart then v.apart else v
  let jpeg := match file with | .photo _ => true | _ => false
  let behind : Std.HashMap (Nat × Nat × Nat) (Array Rat) := .ofList found.behind
  { ways := found.ways, tie := found.tie, behind := fun plane x y => (behind[(plane, x, y)]?).getD #[]
    meant := if jpeg then file.values.map change else none
    taken := if jpeg then file.values.map (apart ∘ change) else file.values.map (change ∘ apart) }

/-- The same for a screen. This program doesn't look for a still picture that shows the same. -/
def Found.screen (found : Found) : Loss.ScreenChoice :=
  let behind : Std.HashMap (Nat × Nat × Nat) (Array Rat) := .ofList found.behind
  .shown { ways := found.ways, tie := found.tie, behind := fun plane x y => (behind[(plane, x, y)]?).getD #[] }

/-- Everything in the order of `Between`, and whether a lossy result is compared with a picture made from planes -/
def evidence (f : File) : Input (Between × List Found) := do
  let yes := choice f [false, true]
  let between : Between := {
    n := ← number f
    parts := ← several f do return { n := ← number f, coarse := ← yes, smooth := ← yes, samples := ← samples f }
    smooth := ← yes
    frames := ← several f (picture f)
    reductions := ← several f do
      return { kernel := ← choice f [.average, .lanczos, .sparse], across := ← several f (weights f), down := ← several f (weights f) }
    reduced := ← several f (picture f) }
  let losses ← several f (found f)
  return ({ between with direct := ← yes }, losses)

/-- The pixels of a picture that has them without losses -/
def pixels : Step → Option Picture
  | { image := .pixels p, .. } => some (p.map Light.color)
  | _ => none

/-- What the files say themselves doesn't have to be in the evidence: frames of the source
    with exact pixels, and the smaller pictures if all frames of the result have these -/
def complete (b : Between) (found : List Found) (source target : Movie) : Between :=
  let own := source.steps.map pixels
  let blank (w h : Nat) : Picture := .make w h fun _ _ => default
  let shown := (target.steps.mapM pixels).map fun frames => screens target.steps frames (blank target.w target.h)
  { b with
    losses := if target.animated then [] else (found.zip target.steps).map fun (found, step) => found.choice step.image
    screens := if target.animated then found.map (·.screen) else []
    frames := if b.frames.isEmpty && own.any (·.isNone) then [] else
      own.zipIdx.map fun (frame, i) => frame.getD (b.frames.getD i (blank 0 0))
    reduced := if b.reduced.isEmpty then shown.getD [] else b.reduced }

/- ---- Jobs ---- -/

/-- Only files of the formats in Read.lean can be judged. -/
def nobody : Trusted where
  read _ := .error (.undefined "TIFF, AVIF, HEIC, SVG, or something else")
  svg _ := false
  measure _ := .error (.undefined "SVG")
  strict _ := false
  close _ _ _ := false

def numbers (texts : List String) : Read (List Nat) :=
  texts.mapM fun text => match text.toNat? with
    | some n => .ok n
    | none => .error (.damaged "sizes and qualities are numbers")

/-- The false claims for the best way from this source to this result -/
def judge (source result : File) (ways : List File) (options answer : String) : Read (List String) := do
  let words (line : String) := line.trimAscii.toString.splitOn " "
  let format :: rest := words options | .error (.damaged "a job has a format")
  let [quality, width, height] ← numbers rest | .error (.damaged "a job has a format and three numbers")
  let some format := [("webp", Format.webp), ("jpeg", .jpeg), ("baseline-jpeg", .baseline), ("png", .png), ("avif", .avif)].lookup format
    | .error (.damaged "a format has one of five names")
  let limit (n : Nat) := if n = 0 then none else some n
  let job : Job := { file := source, width := limit width, height := limit height, quality, format }
  let name :: type :: rest := words answer | .error (.damaged "an answer has a format and a type")
  let [w, h, frames] ← numbers rest | .error (.damaged "an answer has a format, a type and three numbers")
  let r : Result := { file := result, format := name, contentType := type, w, h, frames }
  rule "the options are allowed" job.valid
  let before ← job.source nobody
  let after ← ({ file := result } : Request).source nobody
  let mut best : Option (List String) := none
  for way in ways do
    let ((b, found), rest) ← (evidence way).run 0
    rule "everything in the evidence is used" (rest = way.size)
    let wrong := ((claims nobody job before after (complete b found before (after.during job before)) r).filter fun (_, holds) => !holds).map (·.1)
    if wrong.isEmpty then return []
    if best.all (wrong.length < ·.length) then best := some wrong
  match best with
  | some wrong => return wrong
  | none => throw (.damaged "there is at least one way")

/-- The samples of a file for its .values -/
def samplesOf (file : File) : Read File := do
  let movie ← ({ file } : Request).source nobody
  let bytes (all : List (Grid UInt8)) : File := all.foldl (fun out plane => out ++ .mk plane.values) .empty
  let head (all : List Nat) : File := .mk (all.flatMap fun n => (List.range 4).map fun i => .ofNat (n / 256 ^ i)).toArray
  let whole (g : Grid Rat) : Grid UInt8 := g.map fun x => .ofNat x.floor.toNat
  if movie.animated then
    let screens := shownScreens movie.steps (.make movie.w movie.h fun _ _ => some (.solid 0 0 0, 0))
    let numbers (x : Rat) : List UInt8 := let n := (x * 2 ^ 16 + 1 / 2).floor.toNat; (List.range 4).map fun i => .ofNat (n / 256 ^ i)
    let pixel : Seen → List UInt8 | some (c, _) => numbers c.r ++ numbers c.g ++ numbers c.b | none => .replicate 12 0
    return screens.foldl (init := head [3, screens.length, movie.w, movie.h]) fun out screen => out ++ .mk (screen.values.flatMap fun seen => (pixel seen).toArray)
  let some step := movie.steps.head? | .error (.damaged "there is a picture")
  match step.image with
  | .pixels p => return head [0, 0, p.w, p.h]
  | .video v => return head [1, 1, v.w, v.h] ++ bytes ([v.y, v.u, v.v] ++ v.alpha.toList)
  | .photo p =>
    let some values := p.values | .error (.undefined "a JPEG file with other colors")
    return head [2, if values.shared then 1 else 0, p.w, p.h] ++ bytes [whole values.y, whole (values.tints.map (·.1)), whole (values.tints.map (·.2))]

/-- The picture made from the planes of a source, for its .planes -/
def planesOf (file : File) (w h : String) (shared : Bool) : Read File := do
  let [w, h] ← numbers [w, h] | .error (.damaged "a size has two numbers")
  let source ← ({ file } : Request).source nobody
  let number (x : Rat) : List UInt8 := let n := ((x * 2 ^ 16 + 1 / 2).floor % 2 ^ 32).toNat; (List.range 4).map fun i => .ofNat (n / 256 ^ i)
  match source.fromPlanes w h shared with
  | some made => return .mk (made.levels.values.flatMap (fun (r, g, b) => (number r ++ number g ++ number b).toArray) ++
      ((made.shared.map (·.values)).getD #[]).flatMap fun (blue, red) => (number blue ++ number red).toArray)
  | none => return .empty

def main (jobs : List String) : IO UInt32 := do
  if let "--values" :: files := jobs then
    for name in files do
      match samplesOf (← IO.FS.readBinFile name) with
      | .ok samples => IO.FS.writeBinFile (name ++ ".values") samples
      | .error fault => throw (IO.userError s!"{name}: {reprStr fault}")
    return 0
  if let ["--planes", w, h, shared, name] := jobs then
    match planesOf (← IO.FS.readBinFile name) w h (shared = "1") with
    | .ok planes => IO.FS.writeBinFile s!"{name}.{w}.{h}.{shared}.planes" planes
    | .error fault => throw (IO.userError s!"{name}: {reprStr fault}")
    return 0
  let mut wrong := 0
  for job in jobs do
    let [source, result, between, options, answer] := (← IO.FS.readFile job).trimAscii.toString.splitOn "\n"
      | throw (IO.userError s!"{job} has not five lines")
    let ways ← (between.splitOn " ").mapM fun (name : String) => IO.FS.readBinFile name
    match judge (← IO.FS.readBinFile source) (← IO.FS.readBinFile result) ways options answer with
    | .ok [] => IO.println s!"{job}: right"
    | .ok all => wrong := 1; IO.println s!"{job}: {"; ".intercalate all}"
    | .error fault => wrong := 1; IO.println s!"{job}: {reprStr fault}"
  return wrong
