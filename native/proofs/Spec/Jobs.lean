import Spec.Read

/-! # What the functions get and give back

`convert()`, `optimize()` and `metadata()`, as docs/api.md describes them. -/

namespace Kotsubu.Spec

/- ---- What they get ---- -/

/-- An image, and the box for its result -/
structure Request where
  file : File
  width : Option Nat := none
  height : Option Nat := none
  /-- Does it use the lite entry of the package? -/
  lite : Bool := false

/-- The formats of results. For JPEG, there are the progressive one and `baseline`. -/
inductive Format where
  | webp | jpeg | baseline | png | avif
  deriving Repr, DecidableEq

/-- What `convert()` and `optimize()` get -/
structure Job extends Request where
  format : Format := .webp
  quality : Nat := 90

/-- Are the options allowed? -/
def Request.valid (r : Request) : Bool :=
  [r.width, r.height].all fun side => side.all fun n => 1 ≤ n && n ≤ 8192

def Job.valid (job : Job) : Bool := job.toRequest.valid && 1 ≤ job.quality && job.quality ≤ 100

/-- Does the result have losses? -/
def Job.lossy (job : Job) : Bool :=
  match job.format with
  | .webp | .avif => job.quality < 100
  | .jpeg | .baseline => true
  | .png => false

/-- Do 2 × 2 pixels of a lossy photo share their color? Files of WebP always have this, and
    JPEG files below quality 90. -/
def Job.halvesColors (job : Job) : Bool := job.format = .webp || job.quality < 90

def Format.kind : Format → Kind
  | .webp => .webp
  | .jpeg | .baseline => .jpeg
  | .png => .png
  | .avif => .avif

/-- Does this file have the format? A progressive JPEG file shows a coarse picture early,
    and every program can read a baseline file. -/
def Format.fits (f : Format) (m : Movie) : Bool :=
  m.kind = f.kind && match f, m.steps with
  | .jpeg, [{ image := .photo p, .. }] => p.progressive
  | .baseline, [{ image := .photo p, .. }] => p.baseline
  | .jpeg, _ | .baseline, _ => false
  | _, _ => true

/-- Can this entry read the kind of file? The lite one has no decoder for AV1 and HEVC. -/
def Request.reads (r : Request) (k : Kind) : Bool := !r.lite || (k != .avif && k != .heic)

/-- Can this entry write the format? -/
def Job.writes (job : Job) : Bool := !job.lite || job.format != .avif

/-- Can the format hold this? JPEG has no animations. -/
def Job.possible (job : Job) (source : Movie) : Bool :=
  source.steps.length ≤ 1 || (job.format != .jpeg && job.format != .baseline)

/- ---- What they give back ---- -/

/-- A result of `convert()` -/
structure Result where
  file : File
  format : String
  contentType : String
  w : Nat
  h : Nat
  frames : Nat

/-- A result of `optimize()` -/
inductive Best where
  /-- The file that it got -/
  | original (file : File) (format contentType : String)
  | encoded (r : Result)

/-- A result of `metadata()` -/
structure Facts where
  format : String
  contentType : String
  byteLength : Nat
  originalWidth : Nat
  originalHeight : Nat
  width : Nat
  height : Nat
  frames : Nat

/-- The codes of errors for images and options. There is also `CODEC_ERROR`, but there is
    never a reason for it. -/
inductive Code where
  | invalidInput | invalidOptions | limitExceeded | unsupportedFormat | unsupportedConversion | decodeFailed
  deriving Repr, DecidableEq

/- ---- What other programs decide ---- -/

/-- Not everything is defined here. What other programs say about the rest is taken as it
    is, and only tests show that it's right. -/
structure Trusted where
  /-- What is in a file that Read.lean leaves out: TIFF, AVIF, HEIC and SVG files, and rare
      kinds of the others. An SVG file is drawn in the size of the result, so this depends
      on the box. -/
  read : Request → Read Movie
  /-- Is the loss of an AVIF picture fine for this quality? The first picture is the one
      that the file should show, and the second one is what it shows. -/
  close : (quality : Nat) → Picture → Picture → Bool

/-- What is in the file of a request -/
def Request.source (r : Request) (t : Trusted) : Read Movie :=
  match read r.file with
  | .error (.undefined _) => t.read r
  | known => known

/-- The size of a picture as it's meant to be seen -/
def Movie.size (m : Movie) : Nat × Nat := if m.orientation < 5 then (m.w, m.h) else (m.h, m.w)

/-- The size of its result -/
def Request.size (r : Request) (source : Movie) : Nat × Nat := fitted source.size.1 source.size.2 r.width r.height

end Kotsubu.Spec
