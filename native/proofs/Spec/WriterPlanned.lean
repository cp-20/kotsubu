import Spec.WriterRequests

/-! # Size and bytes determined before inspecting the return value

Use the original call and the arguments to its bit writers. In particular
a short return, an error return and a different size field cannot change
whether there was room. -/

namespace Kotsubu.Spec.Writer

def checksum (input : File) : File :=
  let s := Deflate.adler32 input
  ⟨#[ (s / 2 ^ 24).toUInt8, (s / 2 ^ 16).toUInt8, (s / 256).toUInt8, s.toUInt8 ]⟩

def zlib (input : File) (blocks : List Block) : Read File := do
  let pieces ← blocks.mapM Block.bits
  return ByteArray.mk #[120, 94] ++ pack .deflate pieces.flatten ++ checksum input

/-- Use the largest cache allowed by this writer for the size calculation.
    Only the named symbols affect the assigned codes. checkImages checks
    the actual alphabet sizes, cache and transforms using the header. -/
def imageBits (k : Kind) (images : List Image) : Read (List Bool) := do
  rule "there is a main image" (!images.isEmpty)
  let pieces ← images.mapM fun im => do
    let tables := im.groups.flatMap fun g => g.tables k (if k = .mask then 0 else 10)
    return im.header ++ (← payload .webp tables.toArray im.tokens)
  return pieces.flatten

def plannedPicture (p : Pixels) (images : List Image) : Read File := do
  rule "the source includes exactly the requested rows and stride" p.valid
  let data := pack .webp (← imageBits .webp images)
  rule "a selected VP8L fits the limit on candidates" (data.size ≤ 4 * p.w * p.h + 33)
  return data

private def headerBytes (h : Header) : List UInt8 :=
  let size := h.2.length + 2
  [255, h.1.toUInt8, (size / 256).toUInt8, size.toUInt8] ++ h.2

def JpegPlan.file (p : JpegPlan) (scans : List Scan) : Read File := do
  rule "the settings of the planned frame" p.settings.valid
  rule "all bands are present" (scans.length = p.scans.length)
  let mut data := asFile ([255, 216] ++ p.headers.flatMap headerBytes)
  for (s, headers) in scans.zip (p.scanHeaders scans) do
    let bits ← payload .jpeg s.tables s.tokens
    data := data ++ asFile (headers.flatMap headerBytes) ++ pack .jpeg bits
  return data ++ ByteArray.mk #[255, 217]

def Emission.planned : Emission → Read File
  | .deflate input blocks runs => do
    let data ← input.source
    rule "one exact list of sequences per coded block" (sourceRuns blocks runs)
    rule "the blocks describe the source rows" (describes data blocks)
    zlib data blocks
  | .vp8l_alpha w h plane search images => do
    rule "one alpha byte per pixel" (sides w h && plane.size = w * h)
    if images.isEmpty then return ByteArray.mk #[0] ++ plane
    let data := pack .webp (← imageBits .webp images)
    let flags ← byte data 0
    rule "a compressed plane uses no filter, or the left one or the gradient after a search"
      (flags = 1 || (search && (flags = 5 || flags = 13)))
    rule "compression is smaller than the raw plane" (data.size < plane.size + 1)
    return data
  | .mask_write w h unseen images => do
    rule "one unseen word per macroblock" (sides w h && unseen.size = ((w + 15) / 16) * ((h + 15) / 16))
    let data := pack .webp (← imageBits .mask images)
    rule "a compressed mask without a filter" ((← byte data 0) = 1)
    rule "the complete mask fits MASK_BYTES" (data.size ≤ 160 + (h + 15) / 16 * (12 * ((w + 15) / 16) + 32))
    return data
  | .vp8l_any p images => plannedPicture p images
  | .vp8l_colors p search images => do
    let data ← plannedPicture p images
    rule "without a search, vp8l_colors writes a palette" (search || (← lowBits data 40 3) = 7)
    return data
  | .vp8l_write_plain p plan images => do
    let data ← plannedPicture p images
    rule "vp8l_write_plain uses the same measured payload" (data.size = plan.size)
    rule "the plan has the original alpha flag" (plan.alpha = p.source.values.any (·.a ≠ 255))
    let [prediction, main] := images | throw (.damaged "the predictor image and the plain data")
    let [g] := main.groups | throw (.damaged "one set of plain codes")
    rule "the codebooks of the plan" (plan.channels = [g.green, g.red, g.blue, g.alpha].map (number .webp))
    let head ← imageBits .webp [prediction]
    rule "the header ends at the first pixel" (8 * plan.head.size + plan.pending.size = head.length + main.header.length)
    rule "the plan leaves fewer than eight clean bits" (plan.pending.size < 8 && plan.pending.value < 2 ^ plan.pending.size)
    rule "the complete header bytes came from the plan" (plan.head.size ≤ 2048 &&
      (data.extract 0 plan.head.size).data = plan.head.data)
    rule "the pending header bits came from the plan" ((← lowBits data (8 * plan.head.size) plan.pending.size) = plan.pending.value)
    return data
  | .jpeg_write s source q scans => do
    rule "the original BGRA bytes and steps" (source.size = 4 * s.w * s.h && q.agrees s source)
    (s.plan q.levels q.gray).file scans
  | .jpeg_write_planes s source q scans => do
    rule "the original padded planes and steps" (source.size = s.planeBytes && q.agrees s source)
    (s.plan q.levels q.gray).file scans

end Kotsubu.Spec.Writer
