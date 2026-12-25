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

/-- The squares of a picture with w · h pixels have codes from these groups. Does a program need
    too much memory for all of their tables, and too much time to build them again and again?

    A program that keeps 320 groups builds each one at most once for a line of squares. So these
    are the pictures where one line has more groups than that, or where all lines together have
    very many. libwebp never writes more than 2,600 squares, and 87 groups are the most that we
    have seen for a photo or a screenshot. -/
def manyGroups (w h : Nat) (groups : Grid Nat) : Bool :=
  let lines := (List.range groups.h).map fun y => different ((List.range groups.w).map fun x => groups.at x y)
  320 < different groups.values.toList && (lines.any (320 < ·) || 4096 + w * h / 1024 < lines.sum)

#guard different [] = 0 && different [7] = 1 && different [3, 1, 3, 2, 1] = 3
-- 320 groups in a line are fine, and 321 are too many.
#guard !manyGroups 1280 4 (.make 320 1 fun x _ => x) && manyGroups 1284 4 (.make 321 1 fun x _ => x)
-- As many as one likes can be in different lines, up to 4096 and one for each 1024 pixels.
#guard !manyGroups 1024 64 (.make 256 16 fun x y => y * 256 + x)
#guard !manyGroups 1024 64 (.make 256 16 fun x y => (y * 256 + x) % 400)
#guard manyGroups 1024 68 (.make 256 17 fun x y => (y * 256 + x) % 400)
#guard !manyGroups 1024 68 (.make 256 17 fun x y => (y * 256 + x) % 300)

/-- The same for a lossless picture in a file. The width is that behind all transforms. -/
def readManyGroups (w h : Nat) : Vp8l.Bits Bool := do
  let (_, inner) ← Vp8l.readTransforms h 5 [] w
  let _ ← Vp8l.readCacheInfo
  let some (_, groups) ← Vp8l.readMetaPrefix inner h | return false
  return manyGroups inner h groups

/-- And for the picture in these chunks. Alpha has no size of its own. -/
def Webp.manyGroups (chunks : List Webp.Chunk) : Bool :=
  let yes (r : Read (Bool × Nat)) : Bool := match r with | .ok (many, _) => many | .error _ => false
  let find (name : String) := (chunks.find? (·.is name)).map (·.payload)
  let whole := (find "VP8L").any fun f => yes (do
    let w := (← lowBits f 8 14) + 1
    let h := (← lowBits f 22 14) + 1
    readManyGroups w h f 40)
  let alpha := (find "ALPH").any fun f => (find "VP8 ").any fun video => yes (do
    if (← byte f 0) % 4 ≠ 1 then return (false, 0)
    -- RFC 6386, 9.1: 14 bits for each side
    readManyGroups ((← little video 6 2) % 2 ^ 14) ((← little video 8 2) % 2 ^ 14) f 8)
  whole || alpha

/-- And for all pictures in a WebP file -/
def hasManyGroups (f : File) (animated : Bool) : Bool :=
  let within (f : File) (i : Nat) : List Webp.Chunk := (Webp.readChunks f f.size i).toOption.getD []
  let riff := (do part f 8 (← little f 4 4) : Read File).toOption.getD .empty
  let chunks := within riff 4
  if animated then chunks.any fun c => c.is "ANMF" && Webp.manyGroups (within c.payload 16)
  else Webp.manyGroups chunks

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
  | .jpeg => 52428800
  | .png => if moving then 2097152 else 16777216
  | .webp => if moving then 6000000 else 12000000
  | .gif => 12000000
  | .tiff => 16777216
  | .bmp | .avif | .heic => 4194304
  | .svg => 2097152

/-- The bytes that a file can have -/
def mostBytes (k : Option Kind) : Nat := if k = some .svg then 2 ^ 20 else 8 * 2 ^ 20

/-- Can there be such a source, if pictures have at most so many pixels? -/
def Request.within (r : Request) (kind : Kind) (w h frames pixels : Nat) : Bool :=
  r.file.size ≤ mostBytes kind &&
  1 ≤ w && w ≤ 8192 && 1 ≤ h && h ≤ 8192 && w * h ≤ pixels &&
  (frames = 1 || (kind.moves && 2 ≤ frames && frames ≤ 1000 && frames * (w * h) ≤ 2 ^ 26))

/-- Can every program read a source of this size? -/
def Request.sure (r : Request) (m : Movie) : Bool :=
  r.within m.kind m.w m.h m.steps.length m.sure && !(m.kind = .webp && hasManyGroups r.file m.animated)

/-- May any of them read it? -/
def Request.allowed (r : Request) (m : Movie) : Bool :=
  r.within m.kind m.w m.h m.steps.length (m.kind.most (m.steps.length > 1 || m.cover))

/- ---- Results ---- -/

/-- Can a result have this size? An AVIF file has squares of 64 × 64 pixels. -/
def Job.holds (job : Job) (w h frames : Nat) : Bool :=
  let whole (n : Nat) := (n + 63) / 64 * 64
  1 ≤ w && w ≤ 8192 && 1 ≤ h && h ≤ 8192 &&
  (frames = 1 || (frames ≤ 1000 && frames * (w * h) ≤ 2 ^ 24)) &&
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

/-- Does this source surely have a result? The file of an animation is always small enough
    if there is room for all frames and the color profile. -/
def Job.sure (job : Job) (source : Movie) : Bool :=
  let (w, h) := job.size source
  let frames := source.steps.length
  let profile := ((job.profile source).map (·.size)).getD 0
  job.toRequest.sure source && job.holds w h frames &&
  (frames = 1 || ((job.format != .avif || (w ≤ 512 && h ≤ 512)) &&
    frames * job.format.most w h + profile ≤ mostAnimation - 1024))

end Kotsubu.Spec
