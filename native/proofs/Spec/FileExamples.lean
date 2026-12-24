import Spec.Contract

/-! # Files with and without mistakes

Small files that keep all rules of their formats, and others that break one of them. Our readers
take most of these, too, because everybody agrees on what they mean. But no result may look
like them (Strict.lean).

At the end, there are examples for errors that come before anybody looks at the picture. -/

namespace Kotsubu.Spec.FileExamples

def bytes (values : List Nat) : File := ⟨(values.map UInt8.ofNat).toArray⟩

/-- The rule that a file breaks -/
def broken (check : File → Read Unit) (file : File) : Option String :=
  match check file with
  | .ok () => none
  | .error (.damaged rule) | .error (.unsupported rule) | .error (.undefined rule) => some rule

/-- These bytes with others from place i on -/
def changed (i : Nat) (others : List Nat) (values : List Nat) : List Nat :=
  values.take i ++ others ++ values.drop (i + others.length)

/- ---- WebP ---- -/

namespace Webp

def chunk (name : String) (data : List Nat) (behind : Nat := 0) : List Nat :=
  ascii name ++ [data.length % 256, data.length / 256, 0, 0] ++ data ++ .replicate (data.length % 2) behind

def riff (chunks : List Nat) (missing : Nat := 0) : File :=
  let size := 4 + chunks.length - missing
  bytes (ascii "RIFF" ++ [size % 256, size / 256, 0, 0] ++ ascii "WEBP" ++ chunks)

/-- The payloads of results with a single pixel: without losses, it's black with half of the alpha,
    or white. The lossy one is white. -/
def half : List Nat := [0x2f, 0, 0, 0, 0x10, 0x07, 0x10, 0x11, 0x05, 0x0c, 0x44, 0x44, 0x04]
def white : List Nat := [0x2f, 0, 0, 0, 0, 0x07, 0xd0, 0xff, 0xfe, 0xf7, 0xbf, 0xff, 0x81, 0x88, 0x88, 0x00]
def lossy : List Nat := [0x90, 0x01, 0x00, 0x9d, 0x01, 0x2a, 1, 0, 1, 0, 0x01, 0x40, 0x26, 0x25, 0x00, 0x01, 0x81, 0xa5, 0x94,
  0x26, 0xf6, 0x00, 0xfe, 0xfe, 0xff, 0x40, 0x00]

/-- What is wrong with a file that has these chunks -/
def check (chunks : List Nat) : Option String := broken Webp.strict (riff chunks)

#guard [half, white].all fun picture => check (chunk "VP8L" picture) = none
#guard check (chunk "VP8 " lossy) = none
-- Our reader looks at the pixels. Others believe the header, and show the first pixel as black.
#guard (readWebp (riff (chunk "VP8L" (changed 4 [0] half)))).isOk
#guard check (chunk "VP8L" (changed 4 [0] half)) = some "alpha_is_used is right"
#guard check (chunk "VP8L" (changed 4 [0x10] white)) = some "alpha_is_used is right"
#guard check (chunk "VP8L" (half ++ [0])) = some "nothing follows the last pixel"
#guard check (chunk "VP8L" half (behind := 1)) = some "the byte behind an odd size is 0"
#guard broken Webp.strict (riff (chunk "VP8L" white ++ [0, 0]) (missing := 2)) = some "the header has the size of the file"
#guard check (chunk "VP8L" half ++ chunk "XYZ " [1, 2]) = some "a longer file has VP8X with 10 bytes"
#guard check (chunk "VP8 " (changed 7 [0x40] lossy)) = some "the picture is shown in its own size"

/-- VP8X for a canvas of 1 × 1 -/
def extended (flags : Nat) (reserved : Nat := 0) : List Nat := chunk "VP8X" [flags, reserved, 0, 0, 0, 0, 0, 0, 0, 0]
def alpha (head : Nat) : List Nat := chunk "ALPH" [head, 128]

#guard check (extended 0x10 ++ alpha 0 ++ chunk "VP8 " lossy) = none
#guard check (extended 0 ++ alpha 0 ++ chunk "VP8 " lossy) = some "the flag for alpha is there"
#guard check (extended 0 ++ chunk "VP8L" half) = some "the flag for alpha is there"
#guard check (extended 0x18 ++ alpha 0 ++ chunk "VP8 " lossy) = some "the flags say what is there"
#guard check (extended 0x10 1 ++ alpha 0 ++ chunk "VP8 " lossy) = some "the flags say what is there"
#guard check (extended 0x10 ++ alpha 0x40 ++ chunk "VP8 " lossy) = some "reserved bits are 0, and the preprocessing is known"
#guard check (extended 0x10 ++ chunk "ALPH" [0, 128, 0] ++ chunk "VP8 " lossy) = some "nothing follows the last pixel"
#guard check (extended 0x10 ++ alpha 0 ++ chunk "VP8 " lossy ++ chunk "XYZ " []) = some "there is one picture, and nothing else"

/-- An animation on a canvas of 1 × 1. Its frames take 10 ms. -/
def moving (frames : List Nat) (settings : List Nat := [0, 0, 0, 0, 0, 0]) : Option String :=
  check (extended 0x12 ++ chunk "ANIM" settings ++ frames)
def shown (picture : List Nat) (bits : Nat := 2) : List Nat :=
  chunk "ANMF" ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, bits] ++ picture)

#guard moving (shown (chunk "VP8L" white) ++ shown (chunk "VP8L" half) ++ shown (alpha 0 ++ chunk "VP8 " lossy)) = none
#guard moving (shown (chunk "VP8L" white) (bits := 6)) = some "reserved bits are 0"
#guard moving (shown (chunk "VP8L" white ++ chunk "XYZ " [])) = some "a chunk with alpha is in front of a lossy picture"
#guard moving (shown (chunk "VP8L" white) ++ chunk "XYZ " []) = some "an animation has its settings and frames, and nothing else"

end Webp

/- ---- PNG ---- -/

namespace Png

def number (n : Nat) : List Nat := [n / 2 ^ 24 % 256, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]

def chunk (type : String) (data : List Nat) : List Nat :=
  number data.length ++ ascii type ++ data ++ number (Png.crc (bytes (ascii type ++ data)))

/-- A zlib stream whose window has 2^(bits + 8) bytes: these bytes, and maybe a block that
    copies three of them from the first pixel on, 300 bytes behind -/
def stream (data : List Nat) (again : Bool := false) (bits : Nat := 7) : List Nat :=
  let head := (16 * bits + 8) * 256
  let size := [data.length % 256, data.length / 256]
  -- The codes for length 3, for distances from 257 on with 43 more, and for the end
  let copy := [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  let packed := (List.range ((copy.length + 7) / 8)).map fun i => ((List.range 8).map fun k => copy.getD (8 * i + k) 0 * 2 ^ k).sum
  let all := if again then data ++ (data.drop (data.length - 300)).take 3 else data
  number (head * 2 ^ 16 + (31 - head % 31) * 2 ^ 16) |>.take 2 |> fun head =>
    head ++ [if again then 0 else 1] ++ size ++ size.map (255 - ·) ++ data ++ (if again then packed else []) ++
      number (Deflate.adler32 (bytes all))

/-- A gray picture with 8 bits for each of its w pixels, in one row -/
def gray (w : Nat) (data : List Nat) (others last : List Nat := []) : File :=
  bytes ([0x89] ++ ascii "PNG" ++ [13, 10, 26, 10] ++ chunk "IHDR" (number w ++ number 1 ++ [8, 0, 0, 0, 0]) ++ others ++
    chunk "IDAT" data ++ chunk "IEND" [] ++ last)

/-- What is wrong with it. Our reader takes all of these. -/
def check (file : File) : Option String :=
  if (readPng file).isOk then broken Png.strict file else some "our reader refuses it"

#guard check (gray 2 (stream [0, 1, 2])) = none
#guard check (gray 2 (stream [0, 1, 2]) (last := [0])) = some "nothing follows IEND"
#guard check (gray 2 (stream [0, 1, 2]) (others := chunk "gAMA" (number 45455))) = none
#guard check (gray 2 (stream [0, 1, 2]) (others := chunk "tEXt" (ascii "a" ++ [0] ++ ascii "b"))) = some "all chunks are for the pixels"
#guard check (gray 2 (stream [0, 1, 2] ++ [0])) = some "nothing follows a zlib stream"
#guard check (gray 2 (stream [0, 1, 2, 3])) = some "nothing follows the last row"
-- A copy from 300 bytes behind needs a window with 512 bytes.
def wide (bits : Nat) : File := gray 303 (stream (0 :: (List.range 300).map (· % 251)) (again := true) bits)
#guard check (wide 1) = none && check (wide 0) = some "no distance is larger than the window"

end Png

/- ---- JPEG ---- -/

namespace Jpeg

def segment (marker : Nat) (data : List Nat) : List Nat := [0xff, marker, (data.length + 2) / 256, (data.length + 2) % 256] ++ data

def jfif (version : List Nat := [1, 1]) (small : List Nat := [0, 0]) : List Nat :=
  segment 0xe0 (ascii "JFIF" ++ [0] ++ version ++ [0, 0, 1, 0, 1] ++ small)

/-- Codes for these values: one has a single bit, and the next one two of them. -/
def table (number : Nat) (values : List Nat) : List Nat :=
  segment 0xc4 ([number] ++ (List.range 16).map (fun i => if i < values.length then 1 else 0) ++ values)

/-- A gray picture with 8 × 8 pixels. Both levels have a code with a single bit 0: no difference to
    the last mean, and nothing else. Ones fill up the byte. -/
def gray (first : List Nat := jfif) (others : List Nat := []) (tables : List Nat := table 0 [0] ++ table 0x10 [0])
    (last coded : Nat := 63) (behind : List Nat := []) : File :=
  bytes ([0xff, 0xd8] ++ first ++ segment 0xdb (0 :: .replicate 64 1) ++ segment 0xc0 [8, 0, 8, 0, 8, 1, 1, 0x11, 0] ++ others ++
    tables ++ segment 0xda [1, 1, 0, 0, last, 0] ++ [coded] ++ [0xff, 0xd9] ++ behind)

def check (file : File) : Option String :=
  if (readJpeg file).isOk then broken Jpeg.strict file else some "our reader refuses it"

#guard check gray = none && check (gray (jfif [1, 2])) = none
#guard [[], jfif [1, 0], jfif [2, 0], jfif (small := [1, 1, 9, 9, 9])].all fun first =>
  check (gray first) = some "JFIF 1.01 or 1.02 comes first, without a small picture"
#guard [gray (others := [0xff]), gray (behind := [0])].all fun file =>
  check file = some "there is nothing between and behind the segments"
#guard check (gray (others := segment 0xfe (ascii "a comment"))) = some "all others are for the picture or its profile"
#guard check (gray (others := segment 0xe2 (ascii "ICC_PROFILE" ++ [0, 1, 2]))) = some "the profile is complete"
-- Some old files have 0 there.
#guard check (gray (last := 0)) = some "a sequential scan ends with level 63"
#guard check (gray (coded := 0)) = some "the last byte is filled up with ones"
-- Codes for values that no picture can have, although nothing uses them
#guard check (gray (tables := table 0 [0, 12] ++ table 0x10 [0])) = some "codes are for possible values"
#guard [0x0b, 0x10].all fun value => check (gray (tables := table 0 [0] ++ table 0x10 [0, value])) = some "codes are for possible values"
-- Without any codes, most programs take those which T.81 calls typical.
#guard check (gray (tables := []) (coded := 0x2b)) = some "the codes of a scan come before it"

end Jpeg

/- ---- Early errors ---- -/

/-- Another program that takes everything with "<svg" for a drawing -/
def other : Trusted where
  read _ := .error (.undefined "something else")
  drawing f := if hasAt f 0 (ascii "<svg") then some ⟨100, 100, true⟩ else none
  strict _ := true
  close _ _ _ := true

def early (file : File) (format : Format := .webp) (lite : Bool := false) (quality : Nat := 90) (width : Option Nat := none) : Option Code :=
  Job.early { file, format, lite, quality, width } other

def photo : File := Jpeg.gray
/-- The first bytes of an AVIF file -/
def avif : File := bytes ([0, 0, 0, 16] ++ ascii "ftypavif" ++ [0, 0, 0, 0])

#guard early photo = none && early avif = none && early (bytes (ascii "<svg/>")) = none
#guard early photo (quality := 0) = some .invalidOptions && early photo (width := some 8193) = some .invalidOptions
#guard early .empty = some .invalidInput && early (bytes (ascii "text")) = some .unsupportedFormat
-- The lite entry neither writes nor reads AVIF files.
#guard early photo (format := .avif) (lite := true) = some .unsupportedFormat && early avif (lite := true) = some .unsupportedFormat
#guard early photo (lite := true) = none && early photo (format := .avif) = none
-- Wrong options count first, then what the entry can't write, and then the file.
#guard early .empty (format := .avif) (lite := true) (quality := 101) = some .invalidOptions
#guard early .empty (format := .avif) (lite := true) = some .unsupportedFormat

end Kotsubu.Spec.FileExamples
