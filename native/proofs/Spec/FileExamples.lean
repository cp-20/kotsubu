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
-- This one is valid, but we don't write it.
#guard check (chunk "VP8L" (changed 12 [0x84] half)) = some "our own promise: the bits behind the last pixel are 0"
-- Transparent black pixels. In the first one, the normal code for green has only symbol 0. In the second one, the code for the
-- lengths has only the length 1. Our reader sees the same picture if the length of this one symbol is 2, but the RFC asks for 1.
def single : List Nat := [0x2f, 0, 0, 0, 0x10, 0x10, 0x40, 0x82, 0xa0, 0x88, 0x08]
def singleLength : List Nat := [0x2f, 0, 0, 0, 0x10, 0, 0, 0x12, 0x44, 0x44, 0]
#guard check (chunk "VP8L" single) = none
#guard check (chunk "VP8L" singleLength) = none
#guard [changed 7 [0x90] single, changed 7 [0x14] singleLength].all fun picture => (readWebp (riff (chunk "VP8L" picture))).isOk &&
  check (chunk "VP8L" picture) = some "a code with a single symbol gives it the length 1"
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
#guard check (extended 0x10 ++ alpha 0x40 ++ chunk "VP8 " lossy) = some "reserved bits are 0, and alpha is as it was"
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

/-- Bytes with these bits, from the lowest one of each on -/
def packed (bits : List Nat) : List Nat :=
  (List.range ((bits.length + 7) / 8)).map fun i => ((List.range 8).map fun k => bits.getD (8 * i + k) 0 * 2 ^ k).sum

/-- A zlib stream whose window has 2^(bits + 8) bytes: these bytes, and maybe a block that
    copies three of them from the first pixel on, 300 bytes behind -/
def stream (data : List Nat) (again : Bool := false) (bits : Nat := 7) : List Nat :=
  let head := (16 * bits + 8) * 256
  let size := [data.length % 256, data.length / 256]
  -- The codes for length 3, for distances from 257 on with 43 more, and for the end
  let copy := [1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  let all := if again then data ++ (data.drop (data.length - 300)).take 3 else data
  number (head * 2 ^ 16 + (31 - head % 31) * 2 ^ 16) |>.take 2 |> fun head =>
    head ++ [if again then 0 else 1] ++ size ++ size.map (255 - ·) ++ data ++ (if again then packed copy else []) ++
      number (Deflate.adler32 (bytes all))

/-- A zlib stream with the bytes 0, 1 and 2, whose block lists so many codes for distances,
    although it needs none -/
def unused (distances : Nat) : List Nat :=
  let low (n count : Nat) : List Nat := (List.range count).map fun k => n / 2 ^ k % 2
  let zeros (n : Nat) := 1 :: low (n - 11) 7
  let bits := low 1 1 ++ low 2 2 ++ low 0 5 ++ low (distances - 1) 5 ++ low 12 4 ++
    -- The length 2 has the code 0, and a row of zeros has the code 1.
    (List.range 16).flatMap (fun k => low (if k = 2 || k = 15 then 1 else 0) 3) ++
    -- 0, 1, 2 and the end have codes with two bits.
    [0, 0, 0] ++ zeros 138 ++ zeros 115 ++ [0] ++ zeros distances ++ [0, 0, 0, 1, 1, 0, 1, 1]
  [0x78, 0x9c] ++ packed bits ++ number (Deflate.adler32 (bytes [0, 1, 2]))

/-- A gray picture, or one of another type, with 8 bits for each sample of its w pixels, in one row -/
def gray (w : Nat) (data : List Nat) (others last : List Nat := []) (type : Nat := 0) : File :=
  bytes ([0x89] ++ ascii "PNG" ++ [13, 10, 26, 10] ++ chunk "IHDR" (number w ++ number 1 ++ [8, type, 0, 0, 0]) ++ others ++
    chunk "IDAT" data ++ chunk "IEND" [] ++ last)

/-- What is wrong with it. Our reader takes all of these. -/
def check (file : File) : Option String :=
  if (readPng file).isOk then broken Png.strict file else some "our reader refuses it"

#guard check (gray 2 (stream [0, 1, 2])) = none
#guard check (gray 2 (stream [0, 1, 2]) (last := [0])) = some "nothing follows IEND"
#guard [chunk "gAMA" (number 45455), chunk "tEXt" (ascii "a" ++ [0] ++ ascii "b")].all fun others =>
  check (gray 2 (stream [0, 1, 2]) (others := others)) = some "all chunks are for the picture, and in the usual order"
#guard check (gray 2 (stream [0, 1, 2]) (others := chunk "PLTE" [1, 2, 3])) = some "only indices need a palette, and it isn't larger than they allow"
#guard check (gray 2 (stream [0, 1, 2] ++ [0])) = some "nothing follows a zlib stream"
#guard check (gray 2 (stream [0, 1, 2, 3])) = some "nothing follows the last row"
-- A copy from 300 bytes behind needs a window with 512 bytes.
def wide (bits : Nat) : File := gray 303 (stream (0 :: (List.range 300).map (· % 251)) (again := true) bits)
#guard check (wide 1) = none && check (wide 0) = some "no distance is larger than the window"
#guard check (gray 2 (unused 30)) = none
#guard [31, 32].all fun count =>
  check (gray 2 (unused count)) = some "there are not more codes for distances than have a meaning"

/-- Two pixels with an index each -/
def indexed (first second : Nat) (palette : List Nat) (others : List Nat := []) (depth : Nat := 8) : File :=
  bytes ([0x89] ++ ascii "PNG" ++ [13, 10, 26, 10] ++ chunk "IHDR" (number 2 ++ number 1 ++ [depth, 3, 0, 0, 0]) ++
    chunk "PLTE" palette ++ others ++ chunk "IDAT" (stream (0 :: if depth = 8 then [first, second] else [first * 128 + second * 64])) ++ chunk "IEND" [])

#guard check (indexed 0 1 [9, 9, 9, 8, 8, 8]) = none && check (indexed 0 1 [9, 9, 9, 8, 8, 8] (depth := 1)) = none
#guard check (indexed 0 1 [9, 9, 9]) = some "each index has a color"
#guard check (indexed 0 1 [9, 9, 9, 8, 8, 8, 7, 7, 7] (depth := 1)) = some "only indices need a palette, and it isn't larger than they allow"
#guard check (indexed 0 1 [9, 9, 9, 8, 8, 8] (chunk "tRNS" [7])) = none
#guard [indexed 0 1 [9, 9, 9, 8, 8, 8] (chunk "tRNS" []), gray 2 (stream [0, 1, 2]) (others := chunk "tRNS" [0, 1])].all fun file =>
  check file = some "only a palette has separate alpha, for some of its colors"

/-- The first bytes of a color profile, and a table without tags -/
def profile (space : String := "RGB ") (tags : Nat := 0) : List Nat :=
  number 132 ++ .replicate 12 0 ++ ascii space ++ .replicate 16 0 ++ ascii "acsp" ++ .replicate 88 0 ++ number tags

/-- A pixel with this profile, whose name is there -/
def tagged (name : String) (profile : List Nat) (behind : List Nat := []) : Option String :=
  check (gray 1 (stream [0, 1, 2, 3]) (others := chunk "iCCP" (ascii name ++ [0, 0] ++ stream profile ++ behind)) (type := 2))

#guard tagged "ICC" profile = none
#guard tagged "a b" profile = some "the name of the color profile only has usual characters"
#guard tagged "ICC" profile [0] = some "nothing follows a zlib stream"
-- One tag has no place, and other colors than red, green and blue mean nothing for our pixels.
#guard [profile (tags := 1), profile (space := "GRAY"), []].all fun wrong => tagged "ICC" wrong = some "the color profile is one"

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
    the last mean, and nothing else. Ones fill up the byte. The only component has this name. -/
def gray (first : List Nat := jfif) (others : List Nat := []) (tables : List Nat := table 0 [0] ++ table 0x10 [0])
    (last coded : Nat := 63) (behind : List Nat := []) (name : Nat := 1) (start : Nat := 0xc0) (steps : List Nat := 0 :: .replicate 64 1)
    (more : List Nat := []) : File :=
  bytes ([0xff, 0xd8] ++ first ++ segment 0xdb steps ++ segment start [8, 0, 8, 0, 8, 1, name, 0x11, 0] ++ others ++
    tables ++ segment 0xda [1, name, 0, 0, last, 0] ++ [coded] ++ more ++ [0xff, 0xd9] ++ behind)

def check (file : File) : Option String :=
  if (readJpeg file).isOk then broken Jpeg.strict file else some "our reader refuses it"

#guard check gray = none && check (gray (jfif [1, 2])) = none
#guard [[], jfif [1, 0], jfif [2, 0], jfif (small := [1, 1, 9, 9, 9])].all fun first =>
  check (gray first) = some "JFIF 1.01 or 1.02 comes first, without a small picture"
#guard [gray (others := [0xff]), gray (behind := [0])].all fun file =>
  check file = some "there is nothing between and behind the segments"
#guard check (gray (others := segment 0xfe (ascii "a comment"))) = some "all others are for the picture or its profile"
/-- A color profile, or a part of it with this number -/
def icc (part all : Nat) (data : List Nat) : List Nat := segment 0xe2 (ascii "ICC_PROFILE" ++ [0, part, all] ++ data)
#guard check (gray (others := icc 1 1 Png.profile)) = none
#guard check (gray (others := icc 1 2 (Png.profile.take 9) ++ icc 2 2 (Png.profile.drop 9))) = none
#guard [icc 1 2 Png.profile, icc 1 1 [], icc 1 1 [1, 2, 3], icc 2 2 (Png.profile.drop 9) ++ icc 1 2 (Png.profile.take 9),
    icc 1 1 Png.profile ++ icc 1 1 Png.profile].all fun others => check (gray (others := others)) = some "the color profile is one"
-- Without the first segment, "RGB" as names would mean other colors. So the names are always the same.
#guard check (gray (name := 2)) = some "the names of the components are 1, 2 and 3 (T.871, 10)"
-- Some old files have 0 there.
#guard check (gray (last := 0)) = some "a sequential scan ends with level 63"
#guard check (gray (coded := 0)) = some "the last byte is filled up with ones"
-- Codes for values that no picture can have, although nothing uses them
#guard check (gray (tables := table 0 [0, 12] ++ table 0x10 [0])) = some "codes are for possible values"
#guard [0x0b, 0x10].all fun value => check (gray (tables := table 0 [0] ++ table 0x10 [0, value])) = some "codes are for possible values"
#guard [segment 0xc4 [], table 2 [0]].all fun others =>
  check (gray (others := others)) = some "a segment for codes has some, and files that aren't progressive only have two of each kind"
#guard check (gray (steps := 16 :: (List.replicate 64 [0, 1]).flatten)) = some "tables have steps with 8 bits"
-- A progressive file has a scan for the means, and others for the rest. Programs may show it early,
-- but only the last bits of all levels make the picture that was meant.
def rest : List Nat := segment 0xda [1, 1, 0, 1, 63, 0] ++ [127]
#guard check (gray (start := 0xc2) (last := 0) (coded := 127) (more := rest)) = none
#guard check (gray (start := 0xc2) (last := 0) (coded := 127)) = some "a finished picture has all bits of all levels"
-- Without any codes, most programs take those which T.81 calls typical.
#guard check (gray (tables := []) (coded := 0x2b)) = some "the codes of a scan come before it"

end Jpeg

/- ---- Many groups in lossless WebP pictures ---- -/

namespace Groups

/-- A number with its count of bits -/
def low : Nat × Nat → List Nat | (value, count) => (List.range count).map fun k => value / 2 ^ k % 2

/-- A picture with 1284 × 4 pixels, or more rows, from these numbers behind its header. -/
def picture (numbers : List (Nat × Nat)) (h : Nat := 4) : List Nat :=
  Png.packed ([(0x2f, 8), (1283, 14), (h - 1, 14), (0, 4)] ++ numbers |>.flatMap low)

/-- A prefix code with a single symbol, 0 -/
def zero : List (Nat × Nat) := [(1, 1), (0, 3)]

/-- All pixels are transparent and have the same group. -/
def one : List Nat := picture ([(0, 3)] ++ (List.replicate 5 zero).flatten)

/-- The squares with 4 × 4 pixels have these groups. The codes of the groups are missing. Green has codes with
    8 bits for all colors: first come the lengths of the codes for the lengths 0 and 8, and then all lengths.
    Red has the symbols 0 and 1. -/
def squares (groups : List Nat) : List Nat := picture (h := 4 * (groups.length / 321)) (
  [(0, 1), (0, 1), (1, 1), (0, 3), (0, 1)] ++
  [(0, 1), (8, 4), (0, 6), (1, 3), (0, 24), (1, 3), (0, 1)] ++ List.replicate 256 (1, 1) ++ List.replicate 24 (0, 1) ++
  [(1, 1), (1, 1), (0, 1), (0, 1), (1, 8)] ++ zero ++ zero ++ zero ++
  (groups.flatMap fun i => [(i % 256, 8), (i / 256, 1)]))

/-- Each square in a single line has another group. -/
def many : List Nat := squares (List.range 321)
/-- There are as many groups, but 200 in one line and 121 in the other. -/
def divided : List Nat := squares ((List.range 321).map (· % 200) ++ (List.range 321).map (200 + · % 121))

/-- A file with this flag for animations -/
def file (flags : Nat) (chunks : List Nat) : File :=
  Webp.riff (Webp.chunk "VP8X" [flags, 0, 0, 0, 1283 % 256, 1283 / 256, 0, 3, 0, 0] ++ chunks)
def frame (picture : List Nat) : List Nat :=
  Webp.chunk "ANMF" ([0, 0, 0, 0, 0, 0, 1283 % 256, 1283 / 256, 0, 3, 0, 0, 10, 0, 0, 0] ++ Webp.chunk "VP8L" picture)
def isSure (file : File) : Bool := (readWebp file).toOption.any (Request.sure { file })

#guard hasManyGroups (Webp.riff (Webp.chunk "VP8L" many)) false 5136
#guard hasManyGroups (file 2 (frame many)) true 5136
-- All frames count together: these add 321 each, and may have 10 more for their pixels.
#guard Webp.groupsOfLines [{ fourCC := ascii "VP8L", payload := bytes divided }] = [200, 121]
#guard !hasManyGroups (file 2 (List.replicate 13 (frame divided)).flatten) true (13 * 1284 * 8)
#guard hasManyGroups (file 2 (List.replicate 14 (frame divided)).flatten) true (14 * 1284 * 8)
-- Without the flag, the frame doesn't matter.
#guard isSure (file 0 (Webp.chunk "VP8L" one)) && isSure (file 0 (frame many ++ Webp.chunk "VP8L" one))

end Groups

/- ---- Early errors ---- -/

/-- Another program that takes everything with "<svg" for a drawing -/
def other : Trusted where
  read _ := .error (.undefined "something else")
  svg f := hasAt f 0 (ascii "<svg")
  measure _ := .ok ⟨100, 100, true⟩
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
