import Spec.Alpha
import Spec.Exif
import Spec.Vp8

/-! # WebP

RFC 9649, section 2. Google publishes the same text as "WebP Container
Specification". A file is a sequence of chunks. In the simple formats there is
just one, with a lossy or a lossless picture. The extended format has a chunk in
front that says what else is there: a color profile, alpha, an animation, or
metadata. -/

namespace Kotsubu.Spec.Webp

/- ---- 2.3: RIFF file format ---- -/

structure Chunk where
  /-- Its name of four bytes -/
  fourCC : List Nat
  payload : File

def Chunk.is (name : String) (c : Chunk) : Bool := c.fourCC == ascii name

/-- All chunks from byte i to the end. Each one takes at least 8 bytes, so
    `steps` never runs out if it starts with the size of the file
    (`readChunks_enough` in WebpMeaning.lean).

    The byte behind a chunk of an odd size has to be 0, but no decoder looks at
    it. The demuxer of libwebp refuses files where it's missing. -/
def readChunks (f : File) : (steps i : Nat) → Read (List Chunk)
  | 0, _ => return []
  | steps + 1, i => do
    if i = f.size then return []
    let fourCC ← (List.range 4).mapM fun k => byte f (i + k)
    let size ← little f (i + 4) 4
    let payload ← part f (i + 8) size
    let next := i + 8 + size + size % 2
    rule "a byte follows a chunk of an odd size" (next ≤ f.size)
    return { fourCC, payload } :: (← readChunks f steps next)

/- ---- 2.7: Extended file format ---- -/

/-- The place of a chunk that one needs to show a file. Metadata and unknown
    chunks may be anywhere. -/
def Chunk.place (c : Chunk) : Option Nat :=
  ["VP8X", "ICCP", "ANIM", "ANMF", "ALPH", "VP8 ", "VP8L"].findIdx? fun name => c.is name

def inOrder (chunks : List Chunk) : Bool :=
  let places := chunks.filterMap (·.place)
  (places.zip (places.drop 1)).all fun (a, b) => a ≤ b

/-- The size and the pixels of a still picture or a frame: one chunk with the
    picture, which may have one with alpha in front of it (2.7.1.2, 2.7.1.3).
    Other chunks don't matter.

    A lossless picture has its own alpha. It should have no other, and most
    programs don't look at it, even if it's damaged. Some refuse the file. -/
def readFrame (chunks : List Chunk) : Read (Nat × Nat × Image) := do
  let (alpha, picture) ← match chunks.filter fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L" with
    | [picture] => pure (none, picture)
    | [alpha, picture] =>
      rule "only alpha is in front of a picture" (alpha.is "ALPH")
      pure (some alpha, picture)
    | _ => .error (.damaged "there is one picture, and alpha at most once")
  if picture.is "VP8L" then
    let p ← readVp8l picture.payload
    return (p.w, p.h, .pixels (p.map Color.light))
  else
    rule "alpha doesn't stand alone" (picture.is "VP8 ")
    let v ← readVp8 picture.payload
    let alpha ← alpha.mapM fun c => readAlpha v.w v.h c.payload
    return (v.w, v.h, .video { v with alpha })

/-- 2.7.1.1: the payload of an ANMF chunk, on a canvas of this size -/
def readAnimationFrame (canvasWidth canvasHeight : Nat) (f : File) : Read Step := do
  let x := (← little f 0 3) * 2
  let y := (← little f 3 3) * 2
  let w := (← little f 6 3) + 1
  let h := (← little f 9 3) + 1
  let duration ← little f 12 3
  let flags ← byte f 15
  rule "a frame is inside of the canvas" (x + w ≤ canvasWidth ∧ y + h ≤ canvasHeight)
  let chunks ← readChunks f f.size 16
  -- Metadata is for the whole file, so it means nothing here.
  rule "a frame has nothing that belongs to the file"
    (chunks.all fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L" || c.place.isNone)
  let (pictureWidth, pictureHeight, image) ← readFrame chunks
  rule "a frame has the size of its picture" (w = pictureWidth ∧ h = pictureHeight)
  return {
    place := ⟨x, y, w, h⟩, image
    -- Blending method: 0 is to blend, and 1 is to replace.
    front := !flags.testBit 1
    after := if flags.testBit 0 then .clear else .keep
    time := duration }

/-- 2.7.1.1: the frames of an animation, and how often they play. The background
    color is only a hint: a viewer may ignore it, and libwebp and all browsers do.
    So the screen is transparent at first, and also where a frame leaves the
    background. Times stay as they are, also very short ones. -/
def readAnimation (canvasWidth canvasHeight : Nat) (chunks : List Chunk) : Read (List Step × Option Nat) := do
  rule "the pictures of an animation are in its frames" (!chunks.any fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L")
  let frames := chunks.filter (·.is "ANMF")
  rule "an animation has frames" (!frames.isEmpty)
  match chunks.filter (·.is "ANIM") with
  | [anim] =>
    let _backgroundColor ← little anim.payload 0 4
    let loopCount ← little anim.payload 4 2
    let steps ← frames.mapM fun c => readAnimationFrame canvasWidth canvasHeight c.payload
    return (steps, if loopCount = 0 then none else some loopCount)
  | _ => .error (.damaged "an animation has one ANIM chunk")

/-- 2.7.1.5: the orientation in the first EXIF chunk. Some programs write a mark
    in front of it which only JPEG files need. -/
def orientation (chunks : List Chunk) : Nat :=
  match chunks.find? (·.is "EXIF") with
  | none => 1
  | some { payload, .. } =>
    exifOrientation (if hasAt payload 0 (ascii "Exif" ++ [0, 0]) then payload.extract 6 payload.size else payload)

/-- 2.7.1.4: the first ICCP chunk -/
def profile (chunks : List Chunk) : Option File := (chunks.find? (·.is "ICCP")).map (·.payload)

/-- The same chunks with VP8X as the first one, if metadata and unknown chunks are in
    front of it -/
def headerFirst (chunks : List Chunk) : List Chunk :=
  let front := chunks.takeWhile (·.place.isNone)
  match chunks.drop front.length with
  | c :: others => if c.is "VP8X" then c :: (front ++ others) else chunks
  | [] => chunks

/-- What is in all these chunks -/
def readMovie (chunks : List Chunk) : Read Movie := do
  let first :: rest := headerFirst chunks | .error (.damaged "a file has a chunk")
  if !first.is "VP8X" then
    -- 2.5 and 2.6: simple formats, whose canvas has the size of the picture. All
    -- decoders read files with more chunks behind it, so these count here too.
    rule "a file begins with VP8X or its picture" (first.is "VP8 " || first.is "VP8L")
    rule "the chunks are in the right order" (inOrder (first :: rest))
    let (w, h, image) ← readFrame (first :: rest)
    return { kind := .webp, w, h, steps := [{ place := ⟨0, 0, w, h⟩, image }], orientation := orientation rest, profile := profile rest }
  -- The flags for a profile, alpha and metadata only repeat what is in the file.
  -- If they are wrong, the chunks count. Reserved bits have no meaning, and new
  -- fields may follow behind the size of the canvas.
  let flags ← byte first.payload 0
  let canvasWidth := (← little first.payload 4 3) + 1
  let canvasHeight := (← little first.payload 7 3) + 1
  rule "a canvas has less than 2^32 pixels" (canvasWidth * canvasHeight < 2 ^ 32)
  let animated := flags.testBit 1
  -- Without the flag for animations, their chunks have to be ignored. For ANMF,
  -- RFC 9649 only says that there should be none.
  let rest := if animated then rest else rest.filter fun c => !(c.is "ANIM" || c.is "ANMF")
  rule "only the first chunk is VP8X" (!rest.any (·.is "VP8X"))
  rule "the chunks are in the right order" (inOrder rest)
  let (steps, plays) ← if animated then readAnimation canvasWidth canvasHeight rest else
    let (w, h, image) ← readFrame rest
    rule "a still picture fills the canvas" (w = canvasWidth ∧ h = canvasHeight)
    pure ([{ place := ⟨0, 0, w, h⟩, image }], some 1)
  return {
    kind := .webp, animated, w := canvasWidth, h := canvasHeight, steps, plays
    orientation := orientation rest, profile := profile rest }

end Kotsubu.Spec.Webp

namespace Kotsubu.Spec

/-- 2.4: the file header, whose size doesn't include the first 8 bytes. What
    follows behind the RIFF chunk doesn't matter. -/
def readWebp (f : File) : Read Movie := do
  rule "a WebP file begins with RIFF" (hasAt f 0 (ascii "RIFF"))
  let size ← little f 4 4
  rule "a RIFF file has at most 2^32 - 10 bytes" (size ≤ 2 ^ 32 - 10)
  let riff ← part f 8 size
  rule "WEBP is the type of the RIFF file" (hasAt riff 0 (ascii "WEBP"))
  Webp.readMovie (← Webp.readChunks riff riff.size 4)

end Kotsubu.Spec
