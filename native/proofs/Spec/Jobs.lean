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
def Job.valid (job : Job) : Bool :=
  [job.width, job.height].all (fun side => side.all fun n => 1 ≤ n && n ≤ 8192) && 1 ≤ job.quality && job.quality ≤ 100

/-- Can this entry read the kind of file? The lite one has no decoder for AV1 and HEVC. -/
def Request.reads (r : Request) (k : Kind) : Bool := !r.lite || (k != .avif && k != .heic)

/-- Can this entry write the format? -/
def Job.writes (job : Job) : Bool := !job.lite || job.format != .avif

/-- Can a file of this kind be an animation? -/
def Kind.moves (k : Kind) : Bool := [.png, .gif, .webp, .avif].contains k

/-- Can the format hold animations? JPEG has none. -/
def Format.moves : Format → Bool
  | .jpeg | .baseline => false
  | _ => true

/-- Can the format hold this? -/
def Job.possible (job : Job) (source : Movie) : Bool := source.steps.length ≤ 1 || job.format.moves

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

/-- Does this file have the format, and pictures as only this format has them with this quality? JPEG
    files are baseline ones with a single scan, which every program can read, or progressive. The
    frames of an AVIF file always have its whole size. -/
def Format.fits (f : Format) (quality : Nat) (m : Movie) : Bool :=
  m.kind = f.kind && m.steps.all fun s => match f, s.image with
  | .webp, .pixels _ | .webp, .video _ | .png, .pixels _ => true
  | .avif, .pixels _ => s.place = ⟨0, 0, m.w, m.h⟩ && !s.front
  | .jpeg, .photo p | .baseline, .photo p =>
    if oneScan (f = .baseline) quality p.w p.h then p.baseline && p.scans = 1 else p.progressive
  | _, _ => false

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

/-- The size that an SVG file asks for, in pixels, as a program has it after reading the
    numbers. Both sides are positive. -/
structure Drawing where
  w : Rat
  h : Rat
  /-- Does it only say which part of the plane it shows (`viewBox`)? Then its size means
      nothing, and it can also become larger if there is a box. -/
  scalable : Bool

/-- Not everything is defined here. What other programs say about the rest is taken as it
    is, and only tests show that it's right. -/
structure Trusted where
  /-- What is in a file that Read.lean leaves out: TIFF, AVIF, HEIC and SVG files, and rare
      kinds of the others. An SVG file is drawn in the size of the result. The frames of an AVIF
      file have exactly the times in the file, which can be fractions. -/
  read : Request → Read Movie
  /-- Is this text an SVG file, valid or not? -/
  svg : File → Bool
  /-- The size that it asks for, or what is wrong with it. Nobody has to draw it for that. -/
  measure : File → Read Drawing
  /-- Does an AVIF file follow all rules of its format? -/
  strict : File → Bool
  /-- Is the loss of an AVIF picture fine for this quality? The first picture is the one
      that the file should show, and the second one is what it shows. -/
  close : (quality : Nat) → Picture → Picture → Bool

/-- The kind of a file, or none if nobody knows it -/
def Trusted.kind (t : Trusted) (f : File) : Option Kind :=
  (signature f).or (if t.svg f then some .svg else none)

/-- Can this drawing have w × h pixels in this box? It keeps its proportions, and both sides
    are rounded down to whole pixels, but have at least one. A program can't calculate the exact
    scale. So it adds 10^-8 before that, or else a side of 100 could become 99. The exact sides
    can need up to twice as much, but always the same for both. -/
def Drawing.fits (d : Drawing) (width height : Option Nat) (w h : Nat) : Bool :=
  let most := (width.map (· / d.w)).toList ++ (height.map (· / d.h)).toList
  let scale := (if d.scalable && !most.isEmpty then most else 1 :: most).min?.getD 1
  let sides := [(w, d.w * scale), (h, d.h * scale)]
  -- The least number that makes both sides long enough
  let more : Rat := sides.foldl (fun most (n, side) => if n ≤ 1 then most else max most (n - side)) 0
  0 < d.w && 0 < d.h && more ≤ 2 / 10 ^ 8 && sides.all fun (n, side) => n = max 1 (side + more).floor.toNat

/-- The size before that, in whole pixels -/
def Drawing.original (d : Drawing) : Nat × Nat :=
  let whole (x : Rat) : Nat := min (2 ^ 30) (max 1 (x + 1 / 2).floor.toNat)
  (whole d.w, whole d.h)

#guard Drawing.fits ⟨300, 200, false⟩ none none 300 200 && Drawing.fits ⟨300, 200, false⟩ (some 600) none 300 200
#guard Drawing.fits ⟨300, 200, true⟩ (some 600) none 600 400 && Drawing.fits ⟨3, 2, true⟩ none none 3 2
#guard Drawing.fits ⟨3, 2, true⟩ (some 100) (some 50) 75 50 && !Drawing.fits ⟨3, 2, true⟩ (some 100) (some 50) 100 66
#guard !Drawing.fits ⟨2, 2, false⟩ none none 1 1 && !Drawing.fits ⟨2, 2, false⟩ none none 1 2
-- Equal sides stay equal, also if they almost have another whole number.
#guard [(1, 1), (2, 2), (1, 2)].map (fun (w, h) => Drawing.fits ⟨2 - 1 / 10 ^ 8, 2 - 1 / 10 ^ 8, false⟩ none none w h) = [true, true, false]
#guard Drawing.fits ⟨101 - 1 / 10 ^ 9, 1 / 9, false⟩ none none 101 1 && !Drawing.fits ⟨0, 2, false⟩ none none 1 2
#guard (Drawing.mk (100 + 1 / 2) (1 / 4) false).original = (101, 1)

/-- What is in the file of a request. Whatever another program says, a file has the kind of
    its first bytes, and all pictures of such a file consist of pixels. An SVG file has one,
    with a size that belongs to what it asks for. Other answers count as if there were none. -/
def Request.source (r : Request) (t : Trusted) : Read Movie :=
  match read r.file with
  | .error (.undefined _) =>
    match t.read r with
    | .ok m =>
      let pixels := m.steps.all fun s => match s.image with | .pixels _ => true | _ => false
      let drawn := m.kind != .svg || (m.steps.map (·.place) = [⟨0, 0, m.w, m.h⟩] && m.orientation = 1 &&
        (t.measure r.file).toOption.any fun d => d.fits r.width r.height m.w m.h)
      if t.kind r.file = some m.kind && pixels && drawn then .ok m else .error (.unsupported "a file that nobody can read")
    | .error (.undefined kind) => .error (.unsupported kind)
    | .error fault => .error fault
  | known => known

/-- So either there is a picture, or a reason why not. Nothing stays undefined. -/
theorem Request.source_defined (r : Request) (t : Trusted) (kind : String) : r.source t ≠ .error (.undefined kind) := by
  unfold Request.source
  split
  · split
    · dsimp only
      split <;> simp
    · simp
    · rename_i fault other _
      intro same
      cases same
      exact other _ rfl
  · rename_i other
    exact fun same => other kind same

/-- The size of a picture as it's meant to be seen -/
def Movie.size (m : Movie) : Nat × Nat := if m.orientation < 5 then (m.w, m.h) else (m.h, m.w)

/-- The size of its result -/
def Request.size (r : Request) (source : Movie) : Nat × Nat := fitted source.size.1 source.size.2 r.width r.height

/- ---- Color profiles ---- -/

/-- Can a result have the color profile of such a source? Animated PNG files have none. AVIF and HEIC files can also have numbers for their colors
    (ITU-T H.273). Whoever reads them gives a profile that says the same. -/
def carries (source : Kind) (result : Format) (moving : Bool) : Bool :=
  [.jpeg, .png, .webp, .tiff, .avif, .heic].contains source && !(moving && result = .png)

/-- The color profile that the result needs. One that says the same as sRGB isn't needed. -/
def Job.profile (job : Job) (source : Movie) : Option File :=
  if carries source.kind job.format (source.steps.length > 1) then source.profile.filter (fun p => fitsProfile p && !saysSrgb p) else none

end Kotsubu.Spec
