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
(native/test/readers/judge.mjs). -/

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

def plane (f : File) : Input (Grid UInt8) := do values f (← number f) (← number f)

/-- A list, whose length comes first -/
def several (f : File) (one : Input α) : Input (List α) := do (List.range (← number f)).mapM fun _ => one

/-- A weight, which can be negative -/
def weight (f : File) : Input Int := do
  let n ← number f
  return if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32

def weights (f : File) : Input Weights := do return { first := ← number f, values := ← several f (weight f) }

def reduced (f : File) : Input Reduced := do
  if (← number f) = 1 then return .planes (← plane f) (← plane f) (← plane f) else return .pixels (← picture f)

/-- Everything in the order of `Between` -/
def evidence (f : File) : Input Between := do
  let yes := choice f [false, true]
  return {
    n := ← number f
    parts := ← several f do return { n := ← number f, coarse := ← yes, smooth := ← yes, samples := ← samples f }
    smooth := ← yes
    frames := ← several f (picture f)
    reductions := ← several f do
      return { kernel := ← choice f [.average, .lanczos, .two], across := ← several f (weights f), down := ← several f (weights f) }
    reduced := ← several f (reduced f)
    targets := ← several f (several f (plane f))
    shown := ← several f (reduced f) }

/-- The pixels of a picture that has them without losses -/
def pixels : Step → Option Picture
  | { image := .pixels p, .. } => some (p.map Light.color)
  | _ => none

/-- What the files say themselves doesn't have to be in the evidence: frames of the source
    with exact pixels, and the smaller pictures if all frames of the result have these -/
def complete (b : Between) (source target : Movie) : Between :=
  let own := source.steps.map pixels
  let blank (w h : Nat) : Picture := .make w h fun _ _ => default
  let shown := (target.steps.mapM pixels).map fun frames => screens target.steps frames (blank target.w target.h)
  { b with
    frames := if b.frames.isEmpty && own.any (·.isNone) then [] else
      own.zipIdx.map fun (frame, i) => frame.getD (b.frames.getD i (blank 0 0))
    reduced := if b.reduced.isEmpty then (shown.getD []).map .pixels else b.reduced }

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
    let (b, rest) ← (evidence way).run 0
    rule "everything in the evidence is used" (rest = way.size)
    let wrong := ((claims nobody job before after (complete b before after) r).filter fun (_, holds) => !holds).map (·.1)
    if wrong.isEmpty then return []
    if best.all (wrong.length < ·.length) then best := some wrong
  match best with
  | some wrong => return wrong
  | none => throw (.damaged "there is at least one way")

def main (jobs : List String) : IO UInt32 := do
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
