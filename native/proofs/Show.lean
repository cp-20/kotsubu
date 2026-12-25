import Spec.Limits
import Spec.Strict
import Spec.Pieces
import Spec.DeflatePlaces
import Spec.LzwPlaces

/-! # What is in a file, as JSON

    lake exe show FILE...

prints a line for each file. Tests compare it with what other programs read
(native/test/readers). Exact fractions are texts like "255/2".

    lake exe show --strict FILE...

prints {} for a WebP, PNG or JPEG file that keeps all rules of its format, as results have
to, or else the first rule that it breaks.

    lake exe show --sure FILE...

prints true for a file that every program for our contract reads (`Request.sure`).

    lake exe show --lzw FILE...

prints what a decoder knows after each LZW code, for native/test/readers/lzw.mjs.

    lake exe show --deflate FILE...

prints what a decoder knows after each step of a zlib stream, and then its data, for
native/test/readers/deflate.mjs. -/

open Kotsubu.Spec

/-- A line of JSON, in pieces -/
abbrev Text := List String

def quoted (s : String) : Text := ["\"", s.replace "\\" "\\\\" |>.replace "\"" "\\\"", "\""]

def list (items : List Text) : Text := ["["] ++ (items.intersperse [","]).flatten ++ ["]"]

def object (fields : List (String × Text)) : Text :=
  ["{"] ++ ((fields.map fun (name, value) => quoted name ++ [":"] ++ value).intersperse [","]).flatten ++ ["}"]

def number [ToString α] (n : α) : Text := [toString n]

def exact (x : Rat) : Text := if x.den = 1 then number x.num else quoted s!"{x.num}/{x.den}"

/-- Numbers in short decimals. That is precise enough for samples. -/
def decimal (x : Rat) : Text := [toString (Float.ofInt (x * 2 ^ 20).floor / 2 ^ 20)]

def bytes (values : Array UInt8) : Text := list (values.toList.map (number ·.toNat))

def light (p : Light) : List Text := [p.r, p.g, p.b, p.a].map exact

def showPhoto (p : Photo) : Text :=
  object [("w", number p.w), ("h", number p.h), ("bits", number p.bits),
    ("space", quoted (reprStr p.space)), ("baseline", number p.baseline), ("progressive", number p.progressive),
    ("scans", number p.scans),
    ("components", list (p.components.map fun c => object [
      ("across", number c.across), ("down", number c.down), ("steps", list (c.steps.toList.map number)),
      ("squares", list ([c.squares.w, c.squares.h].map number)),
      ("levels", list (c.squares.values.toList.map fun square => list (square.toList.map number))),
      ("refined", list (c.refined.toList.map number)),
      ("samples", list ((p.samples c 8 false).values.toList.map decimal))]))]

def showMacroblock (v : Video) (i : Nat) : Text :=
  let m := v.macroblocks.values[i]!
  let s := m.steps
  object [("steps", list ([s.mean, s.waves, s.secondMean, s.secondWaves, s.colorMean, s.colorWaves].map number)),
    ("smoothing", number m.smoothing), ("plain", number m.plain),
    ("pieces", list ((m.pieces (i % v.macroblocks.w) (i / v.macroblocks.w)).map fun p => object [
      ("plane", number p.plane), ("x", number p.x), ("y", number p.y), ("side", number p.side),
      ("terms", list (p.terms.map fun t => list [number t.step, number t.level])),
      ("samples", list (p.samples.toList.map decimal))]))]

def showVideo (v : Video) : Text :=
  object [("w", number v.w), ("h", number v.h), ("y", bytes v.y.values), ("u", bytes v.u.values), ("v", bytes v.v.values),
    ("alpha", match v.alpha with
      | some a => bytes a.values
      | none => ["null"]),
    ("simple", number v.simple), ("sharpness", number v.sharpness),
    ("macroblocks", list ((List.range v.macroblocks.values.size).map (showMacroblock v)))]

def showStep (s : Step) : Text :=
  let (kind, content) : String × Text := match s.image with
    | .pixels p => ("pixels", object [("w", number p.w), ("h", number p.h), ("pixels", list (p.values.toList.flatMap light))])
    | .photo p => ("photo", showPhoto p)
    | .video v => ("video", showVideo v)
  object [("place", list ([s.place.x, s.place.y, s.place.w, s.place.h].map number)), ("front", number s.front),
    ("after", quoted (match s.after with | .keep => "keep" | .clear => "clear" | .restore => "restore")),
    ("time", exact s.time), (kind, content)]

def showMovie (m : Movie) : Text :=
  object [("kind", quoted m.kind.name), ("animated", number m.animated), ("w", number m.w), ("h", number m.h),
    ("sound", number m.sound), ("cover", number m.cover),
    ("plays", match m.plays with | some n => number n | none => ["null"]), ("orientation", number m.orientation),
    ("profile", match m.profile with | some p => bytes p.data | none => ["null"]), ("steps", list (m.steps.map showStep))]

def answer (show' : α → Text) : Read α → Text
  | .ok found => show' found
  | .error (.damaged rule) => object [("damaged", quoted rule)]
  | .error (.unsupported kind) => object [("unsupported", quoted kind)]
  | .error (.undefined kind) => object [("undefined", quoted kind)]

/-- A file with a place in the output, which has four bytes, and a zlib stream -/
partial def showSteps (file : File) : IO Unit := do
  let place := (little file 0 4).toOption.getD 0
  let data := file.extract 4 file.size
  let rec go (s : Streams.State) : IO Unit := do
    if s.status ≠ .running then return
    let s := Streams.step data s
    let status := match s.status with
      | .running => 0
      | .complete => 1
      | .short => 2
      | .wrong => 3
    let next := match s.next with
      | .header => "0"
      | .block => "1"
      | .stored _ => "2"
      | .lengths .. => "3"
      | .symbols .. => "4"
    let more := match s.next with
      | .stored left => s!"{left} "
      | .lengths _ _ count done => s!"{count} {done.size} {done.back?.getD 0} "
      | _ => ""
    let source := if s.to ≤ place then "" else match s.source place with
      | .byte value => s!"byte {value}"
      | .copy from' => s!"copy {from'}"
    IO.println s!"{status} {next} {if s.last then 1 else 0} {s.bit} {s.to} {more}{source}"
    go s
  go {}
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  match unchecked data 0 with
  | .ok (all, stop) => IO.println s!"= {stop} {String.ofList (all.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])}"
  | .error _ => IO.println "="
  IO.println ""

/-- A file with a code size, and with four bytes each, a number of pixels, a pixel and a code. Data
    follows. -/
partial def showCodes (file : File) : IO Unit := do
  let number (i : Nat) : Nat := (little file i 4).toOption.getD 0
  let bits := (file.get! 0).toNat
  let (count, pixel, code) := (number 1, number 5, number 9)
  let data := file.extract 13 file.size
  let rec go (s : Places.State) : IO Unit := do
    if s.status ≠ .running then return
    let s := Places.step bits data count s
    let status := match s.status with
      | .running => 0
      | .complete => 1
      | .short => 2
      | .wrong => 3
    let entry (c : Nat) := if c < 2 ^ bits ∨ 2 ^ bits + 1 < c ∧ c ≤ s.n then s!"{s.start c} {s.length c}" else "-"
    IO.println s!"{status} {s.bit} {s.n} {s.w} {s.to} {entry s.n} {entry code} {s.source (Places.front + pixel)}"
    go s
  go (Places.begin bits)
  IO.println ""

def main (words : List String) : IO Unit := do
  if let "--deflate" :: names := words then
    return ← names.forM fun name => do showSteps (← IO.FS.readBinFile name)
  if let "--lzw" :: names := words then
    return ← names.forM fun name => do showCodes (← IO.FS.readBinFile name)
  let (say, names) : (File → Text) × List String := match words with
    | "--strict" :: names => (fun file => answer (fun () => object []) (strict file), names)
    | "--sure" :: names => (fun file => answer (fun m => number (Request.sure { file } m)) (read file), names)
    | names => (fun file => answer showMovie (read file), names)
  for name in names do
    IO.println (String.join (say (← IO.FS.readBinFile name)))
