import Spec.WriterInputs
import Spec.WriterPictures
import Spec.WriterScans

/-! # Snapshots of emitting calls

All input arrays are snapshots at entry, before a plane is filtered, a
JPEG pixel is changed, or the next row reuses the same window. A record
keeps the local arguments to the bit writers, separately from the bytes
and status later returned. The capacity belongs to the call.

There is no constructor for deflate_measure, deflate_measured, measure_rows,
vp8l_plan_plain or the trials in try_both. The WebP color and general
encoders can reject a candidate with 415 instead of emitting it. Here we
consider their selected plans, within the size limit of vp8l.h. -/

namespace Kotsubu.Spec.Writer

inductive Row where
  | push (filtered : Bool) (data : File)
  | same (first : UInt8)

structure DeflateInput where
  row : Nat
  unit : Nat
  crc : UInt32
  rows : List Row

def DeflateInput.source (a : DeflateInput) : Read File := do
  rule "deflate_start has room for a row" (1 ≤ a.unit && a.unit ≤ 4 && a.unit < a.row && a.row ≤ 32769)
  let mut data := ByteArray.empty
  for r in a.rows do
    match r with
    | .push _ bytes =>
      rule "a nonempty deflate_push" (1 ≤ bytes.size && bytes.size ≤ 32769)
      data := data ++ bytes
    | .same first =>
      data := data ++ ⟨#[first] ++ Array.replicate (a.row - 1) 0⟩
  return data

/-- One RunInput for every coded block. A stored block has no sequence
    writer. Its bytes are checked directly against the source. -/
def sourceRuns : List Block → List RunInput → Bool
  | [], rs => rs.isEmpty
  | .stored _ :: bs, rs => sourceRuns bs rs
  | .coded _ _ _ ts :: bs, r :: rs => r.tokens = some ts && sourceRuns bs rs
  | .coded .. :: _, [] => false

structure Pixels where
  w : Nat
  h : Nat
  stride : Nat
  bgra : Array UInt32

def sides (w h : Nat) : Bool := 1 ≤ w && w ≤ 8192 && 1 ≤ h && h ≤ 8192

def Pixels.valid (p : Pixels) : Bool :=
  sides p.w p.h && p.w ≤ p.stride && p.stride ≤ 8192 && p.bgra.size = (p.h - 1) * p.stride + p.w

def Pixels.source (p : Pixels) : Grid Color :=
  .make p.w p.h fun x y =>
    let v := p.bgra[y * p.stride + x]!
    ⟨(v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8, (v >>> 24).toUInt8⟩

/-- Four by four squares of brightness in row order. High bits record
    other information and do not determine alpha. -/
def maskSource (w h : Nat) (unseen : Array UInt32) : Grid UInt8 :=
  .make w h fun x y =>
    let mask := unseen[(y / 16) * ((w + 15) / 16) + x / 16]!
    let shift := (y / 4 % 4) * 4 + (x / 4 % 4)
    if mask.toNat.testBit shift then 0 else 255

structure PlainInput where
  size : Nat
  alpha : Bool
  head : File
  pending : Word
  channels : List Book

/-- Input and output of the quantizer, observed before the scan writers
    run. The same pixel count is not enough to identify the picture.
    Correctness of the transform and rounding is a separate obligation. -/
structure Quantized where
  input : File
  brightness : Array Nat
  chroma : Array Nat
  levels : Levels
  /-- Does the file leave the colors out? -/
  gray : Bool := false

def Quantized.agrees (q : Quantized) (s : JpegSettings) (data : File) : Bool :=
  q.input.data = data.data && q.brightness = s.steps 0 && q.chroma = s.steps 1 && (!q.gray || s.mayBeGray q.levels)

def JpegSettings.planeBytes (s : JpegSettings) : Nat :=
  let full := ((s.w + 15) / 16 * 16) * ((s.h + 15) / 16 * 16)
  full + 2 * (if s.quality < 90 then full / 4 else full)

/-- Each constructor names the entry point whose result and appended
    bytes must be supplied. The deflate constructor covers deflate_start,
    all the pushes and same rows, and the final deflate_end. -/
inductive Emission where
  | deflate (input : DeflateInput) (blocks : List Block) (runs : List RunInput)
  | vp8l_alpha (w h : Nat) (plane : File) (search : Bool) (images : List Image)
  | mask_write (w h : Nat) (unseen : Array UInt32) (images : List Image)
  | vp8l_colors (source : Pixels) (search : Bool) (images : List Image)
  | vp8l_any (source : Pixels) (images : List Image)
  | vp8l_write_plain (source : Pixels) (plan : PlainInput) (images : List Image)
  | jpeg_write (settings : JpegSettings) (bgra : File) (chosen : Quantized) (scans : List Scan)
  | jpeg_write_planes (settings : JpegSettings) (planes : File) (chosen : Quantized) (scans : List Scan)

/-- vp8l.h reports a status. The other entry points report a boolean. -/
def Emission.success : Emission → Nat
  | .vp8l_alpha .. | .vp8l_colors .. | .vp8l_any .. => 0
  | _ => 1

def Emission.noMemory (call : Emission) : Nat := if call.success = 0 then 413 else 0

/-- An independent observation of the append. The Output pieces are
    concatenated in order, or the live bytes of the Buffer are retained.
    The size field is recorded separately from the bytes. -/
structure Return where
  status : Nat
  size : Nat
  bytes : File

structure Call where
  input : Emission
  prior : File
  /-- Total available bytes, including prior, with workspace and pieces
      available for the call. This is not the size field on return. -/
  capacity : Nat

end Kotsubu.Spec.Writer
