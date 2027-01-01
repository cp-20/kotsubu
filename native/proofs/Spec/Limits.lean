import Spec.Jobs

/-! # How large images can be

docs/api.md has the same numbers for users. There are two limits for most of them.
Everything up to the lower one *surely* has a result, and nothing above the upper one is
*allowed* to have one. In between, it depends on how much memory a program needs. -/

namespace Kotsubu.Spec

/- ---- Groups of codes in lossless WebP pictures ---- -/

/-- How many different numbers are there? -/
def different (numbers : List Nat) : Nat :=
  let sorted := numbers.mergeSort
  min 1 sorted.length + (sorted.zip (sorted.drop 1)).countP fun (a, b) => a ≠ b

/-- The squares of a picture have codes from these groups. How many different ones are in each
    line, if they count at all?

    A program that keeps the tables of 320 groups builds each one at most once for a line of
    squares. So it builds none again and again for a picture that has no more than that. libwebp
    never writes more than 2,600 squares. The most groups that we have seen are 87 for a photo or
    a screenshot, and 15 for a frame of an animation, among 13,702 frames of 80 recordings. -/
def groupsOfLines (groups : Grid Nat) : List Nat :=
  if different groups.values.toList ≤ 320 then [] else
    (List.range groups.h).map fun y => different ((List.range groups.w).map fun x => groups.at x y)

/-- These are the lines of all pictures in a file, and all of its frames together have so many
    pixels, each one as many as the whole canvas. Does a program need too much memory for the
    tables of one line, or too much time to build tables again and again? A still picture is the
    case with a single frame. -/
def manyGroups (pixels : Nat) (lines : List Nat) : Bool :=
  lines.any (320 < ·) || 4096 + pixels / 1024 < lines.sum

#guard different [] = 0 && different [7] = 1 && different [3, 1, 3, 2, 1] = 3
-- 320 groups in a line are fine, and 321 are too many.
#guard !manyGroups 5120 (groupsOfLines (.make 320 1 fun x _ => x)) && manyGroups 5136 (groupsOfLines (.make 321 1 fun x _ => x))
-- As many as one likes can be in different lines, up to 4096 and one for each 1024 pixels.
#guard groupsOfLines (.make 256 16 fun x y => (y * 256 + x) % 400) = List.replicate 16 256
#guard !manyGroups 65536 (List.replicate 16 256) && manyGroups 69632 (List.replicate 17 256)
-- Pictures with 320 groups don't count.
#guard groupsOfLines (.make 256 17 fun x y => (y * 256 + x) % 320) = []
-- Frames with 1024 × 64 pixels add 64 to what they may have together, so only the first ones can have so many.
#guard !manyGroups (2 * 65536) (List.replicate 16 256) && manyGroups (2 * 65536) (List.replicate 32 256)

/-- The same for a lossless picture in a file, from the place behind its size on -/
def readGroupsOfLines (w h : Nat) : Vp8l.Bits (List Nat) := do
  let (_, inner) ← Vp8l.readTransforms h 5 [] w
  let _ ← Vp8l.readCacheInfo
  let some (_, groups) ← Vp8l.readMetaPrefix inner h | return []
  return groupsOfLines groups

/-- And for the picture in these chunks. Alpha has no size of its own. -/
def Webp.groupsOfLines (chunks : List Webp.Chunk) : List Nat :=
  let found (r : Read (List Nat × Nat)) : List Nat := match r with | .ok (lines, _) => lines | .error _ => []
  let find (name : String) := (chunks.find? (·.is name)).map (·.payload)
  let whole := (find "VP8L").map fun f => found (do
    let w := (← lowBits f 8 14) + 1
    let h := (← lowBits f 22 14) + 1
    readGroupsOfLines w h f 40)
  let alpha := (find "ALPH").bind fun f => (find "VP8 ").map fun video => found (do
    if (← byte f 0) % 4 ≠ 1 then return ([], 0)
    -- RFC 6386, 9.1: 14 bits for each side
    readGroupsOfLines ((← little video 6 2) % 2 ^ 14) ((← little video 8 2) % 2 ^ 14) f 8)
  whole.getD [] ++ alpha.getD []

/-- And for all pictures in a WebP file together -/
def hasManyGroups (f : File) (animated : Bool) (pixels : Nat) : Bool :=
  let within (f : File) (i : Nat) : List Webp.Chunk := (Webp.readChunks f f.size i).toOption.getD []
  let riff := (do part f 8 (← little f 4 4) : Read File).toOption.getD .empty
  let chunks := within riff 4
  manyGroups pixels <|
    if animated then (chunks.filter (·.is "ANMF")).flatMap fun c => Webp.groupsOfLines (within c.payload 16)
    else Webp.groupsOfLines chunks

/- ---- Sources ---- -/

/-- Is it of a kind that needs much more memory than other photos? With so many scans, a
    program keeps all levels while it reads the file. -/
def Photo.rare (p : Photo) : Bool := p.scans > 128

/-- The most pixels in a source that every program for this contract can read.

    For TIFF, AVIF and HEIC, docs/api.md has limits which depend on how these files are made.
    That isn't defined here, so nothing is sure about them, and only tests show that such files
    convert. An SVG file can need any amount of memory. -/
def Movie.sure (m : Movie) : Nat :=
  let moving := m.steps.length > 1
  match m.kind with
  -- What another program tells about a photo doesn't say whether it's a rare one.
  | .jpeg => if m.steps.all fun s => match s.image with | .photo p => !p.rare | _ => false then 52428800 else 2097152
  | .png => if moving || m.cover then 2097152 else 12000000
  | .webp | .gif => if moving then 2097152 else 12000000
  | .bmp => 4194304
  | .tiff | .avif | .heic | .svg => 0

/-- The most pixels that any program may read. An SVG file has as many as its result. -/
def Kind.most (k : Kind) (moving : Bool) : Nat :=
  match k with
  | .jpeg | .heic => 209715200
  | .png => if moving then 2097152 else 52428800
  | .webp => if moving then 6000000 else 52428800
  | .gif => 12000000
  | .tiff => 52428800
  | .avif => if moving then 4194304 else 52428800
  | .bmp => 4194304
  | .svg => 2097152

/-- The bytes that a file can have, if it's an animation or not. Above `sureBytes`, a program can run out of memory. -/
def mostBytes (k : Option Kind) (moving : Bool := false) : Nat :=
  if k = some .svg then 2 ^ 20 else if k = some .bmp || (k = some .png && moving) then 8 * 2 ^ 20 else 32 * 2 ^ 20

/-- The longest side of a picture, if it's an animation or not. A JPEG file with more than 8192 only becomes a picture of at most
    half the size. -/
def Kind.side (k : Kind) (moving : Bool) : Nat :=
  if k = .jpeg || k = .heic || (!moving && (k = .png || k = .webp || k = .tiff || k = .avif)) then 16384 else 8192

/-- Up to here, every program has enough memory for a file. -/
def sureBytes (k : Kind) : Nat := if k = .svg then 2 ^ 20 else 8 * 2 ^ 20

/- ---- Animations ---- -/

/-- The smallest rectangle around both -/
def Rect.join (a b : Rect) : Rect :=
  let x := min a.x b.x
  let y := min a.y b.y
  ⟨x, y, max (a.x + a.w) (b.x + b.w) - x, max (a.y + a.h) (b.y + b.h) - y⟩

/-- Where each frame can change what is on the screen. The first one counts with all of it. Before
    another one is drawn, the last one may have to go away, and then its place changes too. -/
def Movie.parts (m : Movie) : List Rect :=
  ⟨0, 0, m.w, m.h⟩ :: (m.steps.zip m.steps.tail).map fun (last, s) =>
    if last.after = .keep then s.place else last.place.join s.place

/-- The pixels that a frame counts with, if it changes this part of a screen. A program also needs a
    little time for the rest of the screen. No frame counts more than all of it. -/
def counted (w h : Nat) (part : Rect) : Nat := min (w * h) (part.w * part.h + w * h / 16)

/-- The pixels of all frames together -/
def Movie.pixels (m : Movie) : Nat := (m.parts.map (counted m.w m.h)).sum

/-- And for its result of w × h pixels, before it's turned. Each part has all new pixels whose area
    has something of the old part. -/
def Movie.pixelsIn (m : Movie) (w h : Nat) : Nat :=
  let reduced (start size old new : Nat) : Nat := ((start + size) * new + old - 1) / old - start * new / old
  (m.parts.map fun p => counted w h { p with w := reduced p.x p.w m.w w, h := reduced p.y p.h m.h h }).sum

/-- The least that so many frames can have together. Nothing else is known about a damaged file. -/
def leastPixels (w h frames : Nat) : Nat := w * h + (frames - 1) * (w * h / 16)

#guard
  let step (x y w h : Nat) (after : After) : Step := { place := ⟨x, y, w, h⟩, image := .pixels (.make w h fun _ _ => default), after }
  let m : Movie := { kind := .gif, w := 32, h := 10, steps := [step 4 2 2 2 .restore, step 8 1 3 2 .keep, step 31 9 1 1 .keep] }
  m.pixels = 320 + (7 * 3 + 20) + (1 + 20) && m.pixelsIn 8 5 = 40 + (2 * 2 + 2) + (1 + 2)

/-- Can there be such a source, if pictures have at most so many pixels, and all frames together
    have `total`? -/
def Request.within (r : Request) (kind : Kind) (bytes side w h frames total pixels : Nat) : Bool :=
  r.file.size ≤ bytes &&
  1 ≤ w && w ≤ side && 1 ≤ h && h ≤ side && w * h ≤ pixels &&
  (frames = 1 || (kind.moves && 2 ≤ frames && frames ≤ 2000 && total ≤ 2 ^ 29))

/-- Can every program read a source of this size? -/
def Request.sure (r : Request) (m : Movie) : Bool :=
  r.within m.kind (sureBytes m.kind) 8192 m.w m.h m.steps.length m.pixels m.sure &&
  !(m.kind = .webp && hasManyGroups r.file m.animated (min (m.w * m.h * m.steps.length) (2 ^ 26)))

/-- May any of them read it? -/
def Request.allowed (r : Request) (m : Movie) : Bool :=
  let moving := m.steps.length > 1 || m.cover
  r.within m.kind (mostBytes m.kind moving) (m.kind.side moving) m.w m.h m.steps.length m.pixels (m.kind.most moving)

/- ---- Results ---- -/

/-- Can a result have this size? An AVIF file has squares of 64 × 64 pixels, and its frames always
    count as a whole. For others, `Job.together` says more if the source is known. -/
def Job.holds (job : Job) (w h frames : Nat) : Bool :=
  let whole (n : Nat) := (n + 63) / 64 * 64
  1 ≤ w && w ≤ 8192 && 1 ≤ h && h ≤ 8192 &&
  (frames = 1 || (frames ≤ 2000 && (if job.format = .avif then frames * (w * h) else leastPixels w h frames) ≤ 2 ^ 27)) &&
  match job.format with
  | .webp => w * h ≤ if job.quality < 100 then 6000000 else 2400000
  | .avif => whole w * whole h ≤ 1200000
  | _ => w * h ≤ 6000000

/-- The bytes that an animation can have -/
def mostAnimation : Nat := 12 * 2 ^ 20

/-- The bytes that a frame of an animation can have. So a program needs a way to write any
    pixels with at most so many bytes, however little they compress. It has to be a promise of
    the encoder that nobody can check on its result. For AVIF, it's neither proven nor measured
    yet that ours keeps it. -/
def Format.most (f : Format) (w h : Nat) : Nat :=
  match f with
  | .webp => 4 * w * h + 128
  | .avif => 8 * w * h + 4096
  | _ => (4 * w + 1) * h * 101 / 100 + 256

/-- Do all frames of this animation together have few enough pixels, before and after they are reduced?
    For AVIF, each one is a whole picture. -/
def Job.together (job : Job) (source : Movie) : Bool :=
  let (w, h) := job.size source
  let frames := source.steps.length
  if job.format = .avif then frames * (source.w * source.h) ≤ 2 ^ 29 && frames * (w * h) ≤ 2 ^ 27
  else source.pixels ≤ 2 ^ 29 && (if source.orientation < 5 then source.pixelsIn w h else source.pixelsIn h w) ≤ 2 ^ 27

/-- Does this source surely have a result? The file of an animation is always small enough
    if there is room for all frames and the color profile. -/
def Job.sure (job : Job) (source : Movie) : Bool :=
  let (w, h) := job.size source
  let frames := source.steps.length
  let profile := ((job.profile source).map (·.size)).getD 0
  job.toRequest.sure source && job.holds w h frames &&
  (frames = 1 || (job.together source && (job.format != .avif || (w ≤ 512 && h ≤ 512)) &&
    frames * job.format.most w h + profile ≤ mostAnimation - 1024))

end Kotsubu.Spec
