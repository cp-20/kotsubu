import Spec.Read
import Spec.Contract

/-! # Is a result right?

    lake exe judge JOB...

reads four lines for each JOB: the names of the source, of the result and of the
file with the pictures between, and "FORMAT QUALITY WIDTH HEIGHT", with 0 for a
side without a limit. It prints the claims that are false. A test makes these
files (native/test/judge). -/

open Kotsubu.Spec

/-- Numbers of 32 bits and samples, one after the other -/
abbrev Input := StateT Nat Read

def next (f : File) : Input Nat := do
  let at' ← get
  set (at' + 4)
  little f at' 4

def samples (f : File) (w h : Nat) : Input (Grid UInt8) := do
  let at' ← get
  set (at' + w * h)
  let found ← part f at' (w * h)
  return .make w h fun x y => found.get! (y * w + x)

def picture (f : File) : Input Picture := do
  let w ← next f
  let h ← next f
  let all ← samples f (4 * w) h
  return .make w h fun x y => ⟨all.at (4 * x) y, all.at (4 * x + 1) y, all.at (4 * x + 2) y, all.at (4 * x + 3) y⟩

def plane (f : File) : Input (Grid UInt8) := do samples f (← next f) (← next f)

def several (f : File) (one : Input α) : Input (List α) := do (List.range (← next f)).mapM fun _ => one

/-- The pictures between, in the order of `Between` -/
def between' (f : File) : Input Between := do
  return {
    n := ← next f
    parts := ← several f do
      return { n := ← next f, coarse := (← next f) = 1, smooth := (← next f) = 1, samples := ← plane f }
    smooth := (← next f) = 1
    frames := ← several f (picture f)
    kernel := match ← next f with | 0 => .average | 1 => .lanczos | _ => .two
    reduced := ← several f do
      if (← next f) = 0 then return .pixels (← picture f) else return .planes (← plane f) (← plane f) (← plane f)
    targets := ← several f (several f (plane f))
    ends := (← several f (next f)).map Int.ofNat }

def judge (source result between : File) (settings : String) : Read (List String) := do
  let [format, quality, width, height] := settings.trimAscii.toString.splitOn " "
    | .error (.damaged "a job has four settings")
  let limit (text : String) := match text.toNat! with | 0 => none | n => some n
  let job : Job := {
    file := source, width := limit width, height := limit height, quality := quality.toNat!
    format := match format with | "webp" => .webp | "jpeg" => .jpeg | "baseline-jpeg" => .baseline | "png" => .png | _ => .avif }
  let from' ← read source
  let to ← read result
  let (b, rest) ← (between' between).run 0
  rule "everything in the evidence is used" (rest = between.size)
  let kind := match job.format with
    | .webp => "webp"
    | .png => "png"
    | .avif => "avif"
    | _ => "jpeg"
  let r : Result := { file := result, format := kind, contentType := "image/" ++ kind, w := to.w, h := to.h, frames := to.steps.length }
  return ((claims job from' to b r).filter (!·.2)).map (·.1)

def main (jobs : List String) : IO UInt32 := do
  let mut wrong := 0
  for job in jobs do
    let [source, result, between, settings] := (← IO.FS.readFile job).trimAscii.toString.splitOn "\n"
      | throw (IO.userError s!"{job} has not four lines")
    match judge (← IO.FS.readBinFile source) (← IO.FS.readBinFile result) (← IO.FS.readBinFile between) settings with
    | .ok [] => IO.println s!"{job}: right"
    | .ok all => wrong := 1; IO.println s!"{job}: {", ".intercalate all}"
    | .error fault => wrong := 1; IO.println s!"{job}: {reprStr fault}"
  return wrong
