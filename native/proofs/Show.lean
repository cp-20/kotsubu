import Spec.Strict
import Spec.Pieces

/-! # What is in a file, as JSON

    lake exe show FILE...

prints a line for each file. Tests compare it with what other programs read
(native/test/readers). Exact fractions are texts like "255/2".

    lake exe show --strict FILE...

prints {} for a WebP, PNG or JPEG file that keeps all rules of its format, as results have
to, or else the first rule that it breaks. -/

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

/-- Does a file keep all rules of its format? -/
def strict (f : File) : Read Unit :=
  match signature f with
  | some .webp => Webp.strict f
  | some .png => Png.strict f
  | some .jpeg => Jpeg.strict f
  | _ => .error (.undefined "other files than WebP, PNG and JPEG")

def answer (show' : α → Text) : Read α → Text
  | .ok found => show' found
  | .error (.damaged rule) => object [("damaged", quoted rule)]
  | .error (.unsupported kind) => object [("unsupported", quoted kind)]
  | .error (.undefined kind) => object [("undefined", quoted kind)]

def main (words : List String) : IO Unit := do
  let (rules, names) := match words with
    | "--strict" :: names => (true, names)
    | names => (false, names)
  for name in names do
    let file ← IO.FS.readBinFile name
    IO.println (String.join (if rules then answer (fun () => object []) (strict file) else answer showMovie (read file)))
