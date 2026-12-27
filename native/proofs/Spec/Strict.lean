import Spec.Read

/-! # Files without any mistakes

The readers also take files that break some rules of their formats, if everybody agrees on
what they mean. Results keep all rules, because other programs can be stricter. They also have
nothing that means something for others, but not for us: a chunk or segment that our readers
skip could change the colors in a browser. -/

namespace Kotsubu.Spec

/- ---- WebP (RFC 9649) ---- -/

namespace Vp8l

/-- "When coding a single leaf node using the normal code length code, all but one code length are zeros, and the
    single leaf node value is marked with the length of 1 -- even when no bits are consumed when that single leaf
    node tree is used" (3.7.2.1). Our reader takes any other length for the same, as all do (`codeOf`). -/
def marksSingle (lengths : List Nat) : Bool :=
  match lengths.filter (· ≠ 0) with
  | [length] => length = 1
  | _ => true

/-- The lengths from which readNormalCode makes a code: those for the code of the lengths, and then all others -/
def readNormalLengths (size : Nat) : Bits (List Nat × List Nat) := do
  let numCodeLengths := 4 + (← readBits 4)
  let codeLengthCodeLengths ← (kCodeLengthCodeOrder.take numCodeLengths).mapM fun s => return (s, ← readBits 3)
  let maxSymbol ← if (← readBits 1) = 0 then pure size else
    let lengthNBits := 2 + 2 * (← readBits 3)
    pure (2 + (← readBits lengthNBits))
  let lengths := (List.range 19).map fun s => (codeLengthCodeLengths.lookup s).getD 0
  return (lengths, ← readLengths (← codeOf lengths) maxSymbol size 8)

/-- Check the lengths of the code at bit i, and find the end of the code. -/
def strictCode (f : File) (size i : Nat) : Read Nat := do
  if (← lowBit f i) = 0 then
    let ((ofLengths, ofSymbols), _) ← readNormalLengths size f (i + 1)
    rule "a code with a single symbol gives it the length 1" (marksSingle ofLengths && marksSingle ofSymbols)
  return (← readCode size f i).2

/-- The same for the five codes of a group -/
def strictGroup (f : File) (cacheBits i : Nat) : Read Nat :=
  [256 + 24 + cacheSize cacheBits, 256, 256, 256, 40].foldlM (fun i size => strictCode f size i) i

/-- The same for the only group of an image that belongs to a transform or says which groups there are -/
def strictEntropyCodedImage (f : File) (i : Nat) : Read Unit := do
  let (cacheBits, i) ← readCacheInfo f i
  let _ ← strictGroup f cacheBits i

/-- The same for all codes of a picture. Each step has a transform, as in readTransforms, or the end of them. -/
def strictCodes (f : File) (h : Nat) : (steps w i : Nat) → Read Unit
  | 0, _, _ => return ()
  | steps + 1, w, i => do
    if (← lowBit f i) = 0 then
      let (cacheBits, i) ← readCacheInfo f (i + 1)
      let (metaPrefix, next) ← readMetaPrefix w h f i
      let mut next := next
      let mut groups := 1
      if let some (_, metaPrefixCodes) := metaPrefix then
        strictEntropyCodedImage f (i + 4)
        groups := metaPrefixCodes.values.foldl max 0 + 1
      for _ in [:groups] do next ← strictGroup f cacheBits next
    else
      let type ← lowBits f (i + 1) 2
      -- In front of the image are the bits for the size of its squares, or for the number of its colors.
      if type ≠ 2 then strictEntropyCodedImage f (i + 3 + if type = 3 then 8 else 3)
      let ((_, inner), next) ← readTransform w h type f (i + 3)
      strictCodes f h steps inner next

end Vp8l

namespace Webp

/-- Lossless pictures: the header says whether there is alpha, and nothing follows the last
    pixel (3.4). The header has 40 bits.
    The last rule is only a promise of ours, here and for alpha. RFC 9649 doesn't say what the bits behind the last
    pixel are, no decoder looks at them, and files of others with ones there are valid. With zeros, our files don't
    depend on anything that isn't in the picture. -/
def strictVp8l (f : File) : Read Unit := do
  let (p, stop) ← Vp8l.readImage f 0
  Vp8l.strictCodes f p.h 5 p.w 40
  rule "alpha_is_used is right" ((← lowBit f 36) = if p.values.any (·.a ≠ 255) then 1 else 0)
  rule "nothing follows the last pixel" (f.size = (stop + 7) / 8)
  rule "our own promise: the bits behind the last pixel are 0" ((← lowBits f stop (8 * f.size - stop)) = 0)

/-- Lossy ones (RFC 6386, 9.1 and 9.2): no field asks for something that a WebP file can't
    have. -/
def strictVp8 (f : File) : Read Unit := do
  let tag ← little f 0 3
  rule "the version is the one with the normal filter" (tag / 2 % 8 = 0)
  rule "the picture is shown in its own size" ((← little f 6 2) < 2 ^ 14 && (← little f 8 2) < 2 ^ 14)
  let first ← Vp8.Decoder.start (← part f Vp8.tagSize (tag / 32))
  let ((space, clamping), _) ← (return (← Vp8.flag, ← Vp8.flag) : Vp8.Reader (Bool × Bool)).run first
  rule "the colors are YUV, and samples need clamping" (!space && !clamping)

/-- Alpha of w × h pixels (2.7.1.2) -/
def strictAlpha (w h : Nat) (f : File) : Read Unit := do
  let head ← byte f 0
  -- After the other kind of preprocessing, a decoder may smooth it.
  rule "reserved bits are 0, and alpha is as it was" (head / 16 = 0)
  let stop ← if head % 4 = 0 then pure (8 * (1 + w * h)) else do
    Vp8l.strictCodes f h 5 w 8
    pure (← Vp8l.readImageStream w h f 8).2
  rule "nothing follows the last pixel" (f.size = (stop + 7) / 8)
  rule "our own promise: the bits behind the last pixel are 0" ((← lowBits f stop (8 * f.size - stop)) = 0)

/-- The chunks of a picture. Only a lossy one has a chunk for alpha. -/
def strictPicture (w h : Nat) : List Chunk → Read Unit
  | [picture] => if picture.is "VP8L" then strictVp8l picture.payload else strictVp8 picture.payload
  | [alpha, picture] => do
    rule "a chunk with alpha is in front of a lossy picture" (alpha.is "ALPH" && picture.is "VP8 ")
    strictAlpha w h alpha.payload
    strictVp8 picture.payload
  | _ => .error (.damaged "there is one picture, and nothing else")

/-- These chunks from byte i on, in which a byte 0 is behind each odd size -/
def strictChunks (f : File) (i : Nat) : Read (List Chunk) := do
  let chunks ← readChunks f f.size i
  let _ ← chunks.foldlM (init := i) fun i c => do
    let stop := i + 8 + c.payload.size
    let odd := c.payload.size % 2
    rule "the byte behind an odd size is 0" (odd = 0 || hasAt f stop [0])
    return stop + odd
  return chunks

def strictFrame (c : Chunk) : Read Unit := do
  let f := c.payload
  rule "reserved bits are 0" ((← byte f 15) < 4)
  strictPicture ((← little f 6 3) + 1) ((← little f 9 3) + 1) (← strictChunks f 16)

/-- Everything behind the size of a RIFF file. In the extended format, the first chunk says what
    else is there. If it says that there is no alpha, some programs show transparent pixels in
    a color. -/
def strict (f : File) : Read Unit := do
  let movie ← readWebp f
  rule "the header has the size of the file" ((← little f 4 4) + 8 = f.size)
  match ← strictChunks f 12 with
  | [picture] => strictPicture movie.w movie.h [picture]
  | first :: chunks =>
    let flags ← little first.payload 0 4
    rule "a longer file has VP8X with 10 bytes" (first.is "VP8X" && first.payload.size = 10)
    rule "the flags say what is there"
      (flags % 16 = (if movie.animated then 2 else 0) && flags / 32 = (if movie.profile.isSome then 1 else 0))
    let transparent := movie.steps.any fun s => match s.image with
      | .pixels p => p.values.any (·.a ≠ 255)
      | .video v => v.alpha.isSome
      | .photo _ => false
    rule "the flag for alpha is there" (flags / 16 % 2 = 1 ||
      (!transparent && movie.steps.head?.all (·.place = ⟨0, 0, movie.w, movie.h⟩)))
    let chunks ← match chunks with
      | c :: others => pure (if c.is "ICCP" then others else chunks)
      | [] => pure []
    rule "the color profile is one" (movie.profile.all fitsProfile)
    if movie.animated then
      match chunks with
      | anim :: frames => do
        rule "an animation has its settings and frames, and nothing else"
          (anim.is "ANIM" && anim.payload.size = 6 && frames.all (·.is "ANMF"))
        frames.forM strictFrame
      | [] => .error (.damaged "an animation has its settings")
    else strictPicture movie.w movie.h chunks
  | [] => .error (.damaged "a file has a chunk")

end Webp

/- ---- PNG (third edition) ---- -/

namespace Png

/-- A stream from byte i up to the end of its data, which has a window of the right size -/
def strictStream (f : File) (i : Nat) : Read ByteArray := do
  let (data, stop) ← inflate f i (strict := true)
  rule "nothing follows a zlib stream" (stop = f.size)
  return data

/-- The data of w × h pixels has all rows, and nothing else. An index is the number of a color,
    if there are any in the palette. -/
def strictPixels (header : Header) (colors w h : Nat) (compressed : File) : Read Unit := do
  let data ← strictStream compressed 0
  let all ← allRows data w h (header.type.samples * header.depth) (passes header.interlaced) 0
  rule "nothing follows the last row" (data.size = (all.map fun (_, rows) => (rows.map fun row => 1 + row.size).sum).sum)
  rule "each index has a color" (header.type ≠ .indexed || all.all fun (p, rows) => rows.all fun row =>
    (List.range (count w p.column p.right)).all fun k => sample row header.depth k < colors)

/-- A result has a color profile, a palette, and frames of an animation at most, always in the
    same order. Other chunks could mean something for a browser, but not for our reader. -/
def strict (f : File) : Read Unit := do
  let movie ← readPng f
  let chunks ← chunks f f.size 8
  rule "nothing follows IEND" (f.size = 8 + (chunks.map fun c => 12 + c.data.size).sum)
  let header ← header ((find chunks "IHDR").getD .empty)
  let type :: types := chunks.map (·.type) | .error (.damaged "a file has chunks")
  -- Several chunks for the same pixels count as one.
  let types := type :: ((type :: types).zip types).filterMap fun (last, type) =>
    if type = last && ["IDAT", "fdAT"].contains type then none else some type
  let has (type : String) : List String := if types.contains type then [type] else []
  let others := (List.replicate (movie.steps.length - 1) ["fcTL", "fdAT"]).flatten
  rule "all chunks are for the picture, and in the usual order" (types =
    ["IHDR"] ++ has "iCCP" ++ has "acTL" ++ has "PLTE" ++ has "tRNS" ++
    (if movie.animated then ["fcTL", "IDAT"] ++ others else ["IDAT"]) ++ ["IEND"])
  let colors := (join chunks "PLTE").size / 3
  rule "only indices need a palette, and it isn't larger than they allow"
    ((types.contains "PLTE") = (header.type = .indexed) && colors ≤ 2 ^ header.depth)
  rule "only a palette has separate alpha, for some of its colors"
    (!types.contains "tRNS" || (header.type = .indexed && (join chunks "tRNS").size ≤ colors && 0 < (join chunks "tRNS").size))
  if let some iccp := find chunks "iCCP" then
    let name := iccp.toList.takeWhile (· ≠ 0)
    rule "the name of the color profile only has usual characters" (name.all fun c => 0x20 < c && c < 0x7f)
    rule "the color profile is one" (movie.profile.any fitsProfile)
    let _ ← strictStream iccp (name.length + 2)
  strictPixels header colors header.w header.h (join chunks "IDAT")
  (byFrame chunks).2.forM fun (fctl, chunks) => do
    let chunks := chunks.filter (·.type == "fdAT")
    if !chunks.isEmpty then strictPixels header colors (← number fctl 4) (← number fctl 8) (← frameData chunks)

end Png

/- ---- JPEG (T.81, and T.871 for JFIF) ---- -/

namespace Jpeg

/-- How many bytes a segment takes: its marker and length, its data, and for a scan also the
    data with a byte 0 behind each FF, and markers between restart intervals -/
def Segment.size (s : Segment) : Nat :=
  4 + s.data.size + (s.coded.map fun data => data.size + data.toList.count 0xff).sum + 2 * (s.coded.length - 1)

/-- Only values that a picture with 8 bits can have get codes (F.1.2.1.1, F.1.2.2.1, G.1.2.2):
    up to 11 bits for a first level, and up to 10 for others. Values without bits are for the end
    of a square, or in a progressive file of several ones, and for 16 zeros. -/
def strictCodes (progressive : Bool) (data : File) : Read Unit := do
  let tables ← readCodes data 0 [] data.size
  rule "a segment for codes has some, and files that aren't progressive only have two of each kind"
    (!tables.isEmpty && tables.all fun (number, _) => progressive || number % 16 ≤ 1)
  rule "codes are for possible values" (tables.all fun (number, code) => code.values.all fun value =>
    if number < 16 then value ≤ 11 else
      value % 16 ≤ 10 && (0 < value % 16 || value = 0 || value = 0xf0 || progressive))

/-- For samples with 8 bits, steps have 8 bits, too (B.2.4.1). -/
def strictSteps (data : File) : Bool :=
  0 < data.size && data.size % 65 = 0 && (List.range (data.size / 65)).all fun i => (data.get! (65 * i)) < 4

/-- A color profile is in front of the first scan. Its parts are in order, and each one has
    something. -/
def strictProfile (segments : List Segment) : Bool :=
  let parts := segments.filter (·.marker = 0xe2)
  parts.length = (front segments).countP (·.marker = 0xe2) && parts.zipIdx.all fun (part, i) =>
    14 < part.data.size && hasAt part.data 0 (ascii "ICC_PROFILE" ++ [0, i + 1, parts.length])

/-- A file from SOI to EOI, with the segments for its picture and its color profile. The first one
    is that of JFIF, which says what the components mean. -/
def strict (f : File) : Read Unit := do
  let movie ← readJpeg f
  let segments ← segments f (← start f) f.size
  rule "there is nothing between and behind the segments" (f.size = 4 + (segments.map (·.size)).sum)
  let photo ← photo segments (strict := true)
  segments.forM fun s => do
    if s.marker = 0xc4 then strictCodes photo.progressive s.data
    if s.marker = 0xdb then rule "tables have steps with 8 bits" (strictSteps s.data)
    if s.marker = 0xda then
      rule "a sequential scan ends with level 63" (photo.progressive || (← byte s.data (s.data.size - 2)) = 63)
  match segments with
  | jfif :: others =>
    let data := jfif.data
    rule "JFIF 1.01 or 1.02 comes first, without a small picture" (jfif.marker = 0xe0 && data.size = 14 &&
      hasAt data 0 (ascii "JFIF" ++ [0, 1]) && [1, 2].contains (data.get! 6) && hasAt data 12 [0, 0])
    rule "the pixels have a shape" ((← byte data 7) ≤ 2 && 0 < (← big data 8 2) && 0 < (← big data 10 2))
    rule "all others are for the picture or its profile" (others.all fun s =>
      [0xc0, 0xc2, 0xc4, 0xda, 0xdb, 0xdd, 0xe2].contains s.marker)
    rule "the color profile is one" (strictProfile segments && movie.profile.all fitsProfile)
  | [] => .error (.damaged "a file has segments")

end Jpeg

/-- Does a file keep all rules of its format, also those that our readers don't need? -/
def strict (f : File) : Read Unit :=
  match signature f with
  | some .webp => Webp.strict f
  | some .png => Png.strict f
  | some .jpeg => Jpeg.strict f
  | _ => .error (.undefined "other files than WebP, PNG and JPEG")

end Kotsubu.Spec
