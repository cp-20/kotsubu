import Spec.Limits
import Spec.Strict
import Spec.Pieces
import Spec.JpegPlaces
import Spec.DeflatePlaces
import Spec.LzwPlaces
import Spec.Vp8Places
import Spec.GifPlaces
import Spec.JpegStays

/-! # What is in a file, as JSON

    lake exe show FILE...

prints a line for each file. Tests compare it with what other programs read
(native/test/readers). Exact fractions are texts like "255/2".

    lake exe show --strict FILE...

prints {} for a WebP, PNG or JPEG file that keeps all rules of its format, as results have
to, or else the first rule that it breaks.

    lake exe show --sure FILE...

prints true for a file that every program for our contract reads (`Request.sure`).

    lake exe show --counts FILE...

prints how many pixels all frames count with together, in the file and in a result with two
thirds of its size (`Movie.pixels` and `Movie.pixelsIn`).

    lake exe show --lzw FILE...

prints what a decoder knows after each LZW code, for native/test/readers/lzw.mjs.

    lake exe show --vp8 FILE...

prints what it knows after the levels of a macroblock, for native/test/readers/vp8-levels.mjs.

    lake exe show --gif COLUMN ROW BYTE FILE...

prints what a decoder knows about a GIF file after each block, and about this byte of the
data of each image, and this pixel. If the file is valid, all pixels are compared with the
definition. This is for native/test/readers/gif.mjs.

    lake exe show --squares FILE...

prints what a reader knows after each code of a JPEG square, for native/test/readers/squares.mjs.

    lake exe show --deflate FILE...

prints what a decoder knows after each step of a zlib stream, and then its data, for
native/test/readers/deflate.mjs.

    lake exe show --srgb FILE...

prints 1 for each profile that counts as sRGB and 0 for the rest, for native/test/readers/srgb.mjs.

    lake exe show --jpeg-limits

prints what the waves of a square may lose in a JPEG file, for native/test/readers/jpeg-limits.mjs. -/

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
    ("smoothing", number m.smoothing),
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

/-- A file with the inputs of `Vp8.Places.blocks`, see native/test/readers/vp8-levels.c -/
def showLevels (file : File) : IO Unit := do
  let byte (i : Nat) : Nat := (file.get! i).toNat
  let number (i : Nat) : Nat := (little file i 4).toOption.getD 0
  let (head, count) := (15, 4 * 8 * 3 * 11)
  let probs := (Array.range 4).map fun k => (Array.range 8).map fun b => (Array.range 3).map fun c => (Array.range 11).map fun i =>
    byte (head + ((k * 8 + b) * 3 + c) * 11 + i)
  let data := file.extract (head + count) file.size
  let start : Vp8.Places.Coder := { bit := 8, range := 255, value := Jpeg.Places.bitsAt data 0 8 }
  let f := Vp8.Places.blocks probs data start (byte 0 = 1) (number 3).testBit (number 7).testBit
  let status := match f.status with
    | .running => 0
    | .complete => 1
    | .wrong => 2
  let full := String.join ((List.range 25).map fun i => if f.full i then "1" else "0")
  IO.println s!"{status} {f.coder.bit} {f.coder.range} {f.coder.value} {full} {f.levels (byte 1) (byte 2)}"

/-- The name of a value without those of its type -/
def short [Repr α] (value : α) : String := ((reprStr value).splitOn ".").getLast!

/-- What Spec/GifPlaces.lean says about a file. An image has its indices from the definition. -/
partial def showPlaces (x y byte : Nat) (f : File) : IO Unit := do
  let movie := (readGif f).toOption
  let screens := (movie.map GifPlaces.shown).getD []
  let rec joined (j : GifPlaces.Join) : GifPlaces.Join := if j.ended then j else joined (j.step f)
  let rec go (s : GifPlaces.Walk) (seen : GifPlaces.Pixel) (all : List (Nat × GifPlaces.Pixel)) : IO GifPlaces.Walk := do
    if s.status = .ended ∨ s.status = .damaged then return s
    if let some m := movie then
      if s.status = .block ∧ s.images < m.steps.length ∧ ¬(s.at + 12 ≤ f.size ∧ (Places.at0 f s.at = 0x21 ∨ Places.at0 f s.at = 0x2c)) then
        IO.println "WRONG: no other image"
    let next := s.step f
    let (c, i) := (next.image.control, next.image)
    let control (c : Gif.Control) := s!"{(c.transparent.map toString).getD "-"} {short c.after} {c.delay}"
    IO.println s!"{short next.status} {next.at} {control next.control} {next.images} {if next.status = .extension ∨ next.status = .damaged then "-" else toString next.plays}"
    if s.status = .block ∧ next.status = .image then
      let j := joined { «at» := i.data }
      IO.println s!"image {control c} {i.place.x} {i.place.y} {i.place.w} {i.place.h} {i.interlaced} {i.table} {i.colors} {i.bits} {i.data}"
      IO.println s!"data {j.at} {j.size} {if byte < j.size then j.source byte else 0}"
    if s.images = next.images then go next seen all else
    let r := s.image.place
    let j := joined { «at» := s.image.data }
    -- Files with screens that take too long are not for this.
    let few := r.w * r.h < 2 ^ 20
    let some indices := if !few then none else (lzw s.image.bits ⟨.ofFn fun k : Fin j.size => f.get! (j.source k)⟩ (r.w * r.h)).toOption
      | IO.println "no indices"; return next
    let output (p : Nat) : Nat := indices[p - Places.front]!
    let seen := seen.draw f s.image output x y
    IO.println s!"pixel {seen.shown} {seen.below}"
    let all := all.map fun (p, pixel) => (p, pixel.draw f s.image output (p % 2 ^ 16) (p / 2 ^ 16))
    if let some m := movie then
      let some step := m.steps[s.images]? | IO.println "WRONG: another image"
      let some screen := screens[s.images]? | IO.println "WRONG: no screen"
      if step.time ≠ 10 * s.image.control.delay then IO.println "WRONG: the time"
      for (p, pixel) in all do
        if GifPlaces.number (screen.at (p % 2 ^ 16) (p / 2 ^ 16)) ≠ pixel.shown then IO.println s!"WRONG: pixel {p % 2 ^ 16}, {p / 2 ^ 16}"
    go next seen all
  let places := match movie with
    | some m => (List.range m.h).flatMap fun y => (List.range m.w).map fun x => (2 ^ 16 * y + x, {})
    | none => []
  let start := GifPlaces.Walk.start f
  IO.println s!"{GifPlaces.two f 6} {GifPlaces.two f 8} {short start.status} {start.at} {start.table} {start.colors}"
  let last ← go start {} places
  if let some m := movie then
    if last.status ≠ .ended ∨ last.images ≠ m.steps.length ∨ m.plays ≠ (if last.plays = 0 then none else some last.plays) ∨
        (m.w, m.h) ≠ (GifPlaces.two f 6, GifPlaces.two f 8) then IO.println "WRONG: the movie"
    IO.println s!"valid {m.steps.length}"
  IO.println ""

/-- A file with two codes as in a JPEG file, two bytes for the first level of the square before and for a
    level, and the bits of a square -/
partial def showSquare (file : File) : IO Unit := do
  let code (i : Nat) : Jpeg.Code × Nat :=
    let counts := (List.range 16).map fun n => (file.get! (i + n)).toNat
    let stop := i + 16 + counts.sum
    ({ counts, values := (file.extract (i + 16) stop).data.map (·.toNat) }, stop)
  let (dc, i) := code 0
  let (ac, i) := code i
  let level := 1 + (file.get! (i + 1)).toNat % 63
  let data := file.extract (i + 2) file.size
  let rec go (s : Jpeg.Places.State) : IO Unit := do
    if s.status = .wrong then IO.println "wrong"
    else
      IO.println s!"{if s.status = .running then 0 else 1} {s.bit} {s.k} {s.levels 0} {s.levels level}"
      if s.status = .running then go (Jpeg.Places.step ac data s)
  go (Jpeg.Places.begin dc data (16 * (file.get! i).toNat - 2048) 0)
  IO.println ""

/-- For each quality, for brightness and colors: what is left for the square and for its mean if the writer looks at them,
    which knows each strength up to 0.3. Then for each wave its step,
    and up to which part of it a level is left out, usually and if it stands alone. Behind that are the tables of the
    division, and for brightness those of the check. First, there are the waves, and how large and precise the strengths are. -/
def showLimits : IO Unit := do
  for k in List.range 8 do
    IO.println s!"waves {" ".intercalate ((List.range 8).map fun i => toString (wave k (2 * i + 1)))}"
  for k in List.range 64 do
    IO.println s!"strength {JpegWritten.larger k} {JpegWritten.precise k}"
  for quality in List.range' 1 100 do
    for color in [false, true] do
      IO.println s!"{quality} {color.toNat} {64 * (JpegLimits.left quality - 45 / 100) ^ 2} {allowance quality - 1 / 2 - 52 / 100 - 3 / 80}"
      let d := JpegWritten.divisionOf quality color
      let c := JpegWritten.checkOfQuality quality
      if !color then IO.println s!"check {c.rest} {c.mean}"
      for w in (JpegLimits.waves quality color).mergeSort (·.place ≤ ·.place) do
        let limit := JpegLimits.limit w.step (JpegLimits.own w.place) (JpegLimits.most (JpegLimits.leftOut quality color) w.step w.standard)
          (JpegLimits.unit w.place w.step)
        IO.println s!"{w.place} {w.step} {limit false} {limit true} {JpegLimits.unit w.place w.step}"
        IO.println s!"tables {d.factor w.place} {d.shift w.place} {d.none w.place} {d.weak w.place}{if color then "" else s!" {c.scale w.place} {c.eight w.place} {c.half w.place}"}"

def main (words : List String) : IO Unit := do
  if words = ["--jpeg-limits"] then
    return ← showLimits
  if let "--deflate" :: names := words then
    return ← names.forM fun name => do showSteps (← IO.FS.readBinFile name)
  if let "--lzw" :: names := words then
    return ← names.forM fun name => do showCodes (← IO.FS.readBinFile name)
  if let "--vp8" :: names := words then
    return ← names.forM fun name => do showLevels (← IO.FS.readBinFile name)
  if let "--gif" :: x :: y :: byte :: names := words then
    return ← names.forM fun name => do showPlaces x.toNat! y.toNat! byte.toNat! (← IO.FS.readBinFile name)
  if let "--squares" :: names := words then
    return ← names.forM fun name => do showSquare (← IO.FS.readBinFile name)
  let (say, names) : (File → Text) × List String := match words with
    | "--srgb" :: names => (fun file => number (saysSrgb file).toNat, names)
    | "--strict" :: names => (fun file => answer (fun () => object []) (strict file), names)
    | "--sure" :: names => (fun file => answer (fun m => number (Request.sure { file } m)) (read file), names)
    | "--counts" :: names =>
      let reduced (side : Nat) := (2 * side + 2) / 3
      (fun file => answer (fun m => list [number m.pixels, number (m.pixelsIn (reduced m.w) (reduced m.h))]) (read file), names)
    | names => (fun file => answer showMovie (read file), names)
  for name in names do
    IO.println (String.join (say (← IO.FS.readBinFile name)))
