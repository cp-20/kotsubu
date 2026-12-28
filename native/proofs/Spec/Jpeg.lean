import Spec.Exif
import Spec.Files
import Spec.JpegMarkers
import Spec.JpegScans

/-! # JPEG

ITU-T T.81 (ISO/IEC 10918-1) is the standard. A file has tables, the header of a
frame, and one or more scans with the levels of its squares. Applications have
their own segments. JFIF 1.02, Adobe's Technical Note 5116, Exif 2.32 and ICC.1
say what is in some of them.

These definitions have all sequential and progressive files with Huffman codes.
They leave out arithmetic coding, lossless and hierarchical files, and sampling
factors that aren't divisors of the largest one. -/

namespace Kotsubu.Spec.Jpeg

/- ---- Tables (B.2.4) ---- -/

/- A new table replaces the old one with the same number. In these lists the new
   ones come first, so that looking for a number finds the newest one. -/

/-- The steps of all levels in zigzag order, with the number Tq of their table -/
abbrev Steps := List (Nat × Array Nat)

/-- DQT: more tables with steps, from place i on (B.2.4.1) -/
def readSteps (data : File) (i : Nat) (tables : Steps) : (most : Nat) → Read Steps
  | 0 => .ok tables
  | most + 1 => do
    if i = data.size then return tables
    let bytes := (← byte data i) / 16 + 1
    let number := (← byte data i) % 16
    rule "steps have one or two bytes" (bytes ≤ 2)
    rule "tables of steps have the numbers 0 to 3" (number ≤ 3)
    let steps ← (List.range 64).mapM fun k => big data (i + 1 + bytes * k) bytes
    rule "no step is 0" (steps.all (0 < ·))
    readSteps data (i + 1 + bytes * 64) ((number, steps.toArray) :: tables) most

/-- DHT: more codes, from place i on (B.2.4.2) -/
def readCodes (data : File) (i : Nat) (tables : Codes) : (most : Nat) → Read Codes
  | 0 => .ok tables
  | most + 1 => do
    if i = data.size then return tables
    let number ← byte data i
    rule "codes are for first or for other levels, and have the numbers 0 to 3" (number / 16 ≤ 1 && number % 16 ≤ 3)
    let counts ← (List.range 16).mapM fun n => byte data (i + 1 + n)
    let values ← (List.range counts.sum).mapM fun n => byte data (i + 17 + n)
    rule "a table has at most 256 codes" (counts.sum ≤ 256)
    rule "no code only has ones" ((codes 1 0 counts).all fun (bits, code) => code + 1 < 2 ^ bits)
    readCodes data (i + 17 + counts.sum) ((number, { counts, values := values.toArray }) :: tables) most

/- ---- The frame (B.2.2) ---- -/

/-- A component, and what the scans so far have of it -/
structure Channel where
  /-- C, H, V and Tq (Table B.2) -/
  id : Nat
  across : Nat
  down : Nat
  table : Nat
  /-- Its steps, if it had a scan -/
  steps : Option (Array Nat) := none
  /-- For each level, how many low bits are missing. None before its first scan. -/
  low : Nat → Option Nat := fun _ => none
  /-- For each level but the first, did its last bit come in a scan of its own? -/
  refined : Nat → Bool := fun _ => false
  /-- The squares of whole MCUs -/
  squares : Squares

structure Frame where
  w : Nat
  h : Nat
  /-- How many bits each sample has -/
  bits : Nat
  baseline : Bool
  progressive : Bool
  /-- The largest sampling factors of all components -/
  across : Nat
  down : Nat
  channels : List Channel

/-- ⌈n / d⌉ -/
def ceil (n d : Nat) : Nat := (n + d - 1) / d

/-- SOF0, SOF1 and SOF2: the header of a baseline, an extended sequential or a
    progressive frame. `coded` is the number of bytes in all of its scans, and
    `lines` is what DNL says about the height. -/
def readFrame (process coded : Nat) (lines : Option Nat) (data : File) : Read Frame := do
  let bits ← byte data 0
  let h ← big data 1 2
  let w ← big data 3 2
  let n ← byte data 5
  rule "samples have 8 bits, or 12 in files that aren't baseline" (bits = 8 || (bits = 12 && process ≠ 0))
  rule "a picture has a width" (0 < w)
  rule "the number of lines isn't 0" (lines.all (0 < ·))
  supported "a height that only comes behind the first scan" (lines.all (· = h))
  rule "a picture has a height" (0 < h)
  rule "a picture has components" (0 < n)
  supported "two components" (n ≠ 2)
  if 4 < n then .error (.undefined "more than four components")
  rule "a frame header has the length for its components" (data.size = 6 + 3 * n)
  let components ← (List.range n).mapM fun i => do
    let factors ← byte data (7 + 3 * i)
    return (← byte data (6 + 3 * i), factors / 16, factors % 16, ← byte data (8 + 3 * i))
  rule "each component has its own identifier" (components.map (·.1)).Nodup
  rule "sampling factors go from 1 to 4" (components.all fun (_, across, down, _) =>
    1 ≤ across && across ≤ 4 && 1 ≤ down && down ≤ 4)
  rule "tables of steps have the numbers 0 to 3" (components.all fun (_, _, _, table) => table ≤ 3)
  let mostAcross := (components.map fun (_, across, _, _) => across).foldl max 1
  let mostDown := (components.map fun (_, _, down, _) => down).foldl max 1
  if !components.all fun (_, across, down, _) => mostAcross % across = 0 && mostDown % down = 0 then
    .error (.undefined "sampling factors that aren't divisors of the largest one")
  -- The first level of a square has at least one bit, and no component has less than
  -- a square for 32 × 32 pixels. So other rules refuse the same files, but only after
  -- they made room for all squares.
  rule "a picture has at least one bit for 32 × 32 pixels" (w * h ≤ 32 * 32 * (8 * coded))
  return {
    w, h, bits, baseline := process = 0, progressive := process = 2, across := mostAcross, down := mostDown
    channels := components.map fun (id, across, down, table) => {
      id, across, down, table
      squares := .make (ceil w (8 * mostAcross) * across) (ceil h (8 * mostDown) * down) fun _ _ => blank } }

/-- How many squares of a component have a part of the picture, in a row and in a
    column. The largest factors are for w × h samples, and others have fewer
    (A.1.1). Further squares only complete the last MCUs (A.2.4). -/
def Frame.size (frame : Frame) (c : Channel) : Nat × Nat :=
  (ceil (ceil (frame.w * c.across) frame.across) 8, ceil (ceil (frame.h * c.down) frame.down) 8)

/- ---- Scans (B.2.3) ---- -/

/-- Which bits of which levels a scan with n components has (Table B.3).

    Strictly, only the first scan of first levels can have several components (4.10).
    But if a later one has them, its bits have the same order, and all decoders read
    it. -/
def readBand (frame : Frame) (n : Nat) (data : File) (i : Nat) : Read Band := do
  let first ← byte data i
  let last ← byte data (i + 1)
  let high := (← byte data (i + 2)) / 16
  let low := (← byte data (i + 2)) % 16
  if frame.progressive then
    rule "a progressive scan has the first level, or some others of a single component"
      (if first = 0 then last = 0 else first ≤ last && last ≤ 63 && n = 1)
    rule "a scan leaves out at most 13 bits" (high ≤ 13 && low ≤ 13)
    rule "a later scan adds one bit" (high = 0 || high = low + 1)
    return { first, last, high, low }
  else
    -- Some old files have 0 instead of 63 (libjpeg's jdhuff.c knows them). All
    -- decoders read 63.
    rule "a sequential scan has all bits of all levels" (first = 0 && (last = 63 || last = 0) && high = 0 && low = 0)
    return { first, last := 63, high, low }

/-- What a scan changes about a component, besides its squares -/
def Channel.start (c : Channel) (tables : Steps) (band : Band) (baseline : Bool) : Read Channel := do
  let some steps := tables.lookup c.table | .error (.damaged "the steps of a component come before its scans")
  -- If they changed, some decoders would use the first ones, and others the last ones.
  rule "a component has the same steps in all of its scans (B.2.2)" (c.steps.all (· == steps))
  -- T.81 wants this for all samples with 8 bits (B.2.4.1). But libjpeg writes larger
  -- steps for qualities below 24, and says that these files aren't baseline.
  rule "baseline files have steps up to 255 (Table B.4)" (!baseline || steps.all (· ≤ 255))
  rule "the first level comes before the others (G.1.1.1.1)" (band.first = 0 || (c.low 0).isSome)
  let has (k : Nat) : Bool := band.first ≤ k && k ≤ band.last
  rule "each level has a first scan, and then one for each missing bit (G.1.1.1.2)"
    ((List.range 64).all fun k => !has k || c.low k = if band.high = 0 then none else some band.high)
  return { c with
    steps
    low := fun k => if has k then some band.low else c.low k
    refined := fun k => if has k then 0 < band.first && band.high = 1 else c.refined k }

/-- What the segments so far say -/
structure State where
  /-- Do those rules count, too, that no decoder needs? -/
  strict : Bool := false
  /-- The number of bytes in all scans, also in the next ones -/
  coded : Nat
  /-- The height that comes behind the first scan -/
  lines : Option Nat
  steps : Steps := []
  codes : Codes := []
  /-- The number of MCUs in a restart interval. 0 means that there are no intervals. -/
  interval : Nat := 0
  frame : Option Frame := none
  scans : Nat := 0
  /-- The marker of the last segment, at first SOI -/
  last : Nat := 0xd8

/-- The code with this number, if the scan needs it. Programs leave out those that
    it doesn't need, although T.81 wants them. Pictures of videos (Motion JPEG)
    also leave out the typical ones, which a sequential file may do if a decoder
    has them (B.4). Ours has.

    A table itself may also have codes for 16 bits, which only lossless files need
    (Table H.2). -/
def State.code (s : State) (frame : Frame) (needed : Bool) (number : Nat) : Read Code :=
  if !needed then .ok {} else
  match (s.codes ++ if frame.progressive || s.strict then [] else typical).lookup number with
  | some code => do
    rule "codes for first levels say how many bits there are" (16 ≤ number || code.values.all (· ≤ 15))
    return code
  | none => .error (.damaged "the codes of a scan come before it")

/-- The components of a scan, whose header has a byte with Td and Ta for each -/
def State.parts (s : State) (frame : Frame) (band : Band) (channels : List Channel) (data : File) : Read (List Part) :=
  channels.zipIdx.mapM fun (c, i) => do
    let dc := (← byte data (2 + 2 * i)) / 16
    let ac := (← byte data (2 + 2 * i)) % 16
    rule "codes have the numbers 0 to 3, or 0 and 1 in baseline files" (max dc ac ≤ if frame.baseline then 1 else 3)
    return {
      across := c.across, down := c.down
      dc := ← s.code frame (band.first = 0 && band.high = 0) dc
      ac := ← s.code frame (0 < band.last) (16 + ac) }

/-- The squares of all MCUs of a scan (A.2). With several components, an MCU is for
    8 × 8 pixels, multiplied with the largest factors of the frame. -/
def Frame.units (frame : Frame) (channels : List Channel) (parts : List Part) : List (List Place) :=
  match channels with
  | [c] => alone (frame.size c).1 (frame.size c).2
  | _ => interleaved parts (ceil frame.w (8 * frame.across)) (ceil frame.h (8 * frame.down))

/-- SOS: a scan, and its entropy-coded segments -/
def State.scan (s : State) (frame : Frame) (data : File) (coded : List File) : Read Frame := do
  let n ← byte data 0
  rule "a scan has one to four components" (1 ≤ n && n ≤ 4)
  rule "a scan header has the length for its components" (data.size = 4 + 2 * n)
  let ids ← (List.range n).mapM fun i => byte data (1 + 2 * i)
  rule "the components of a scan have the order of the frame" (ids.isSublist (frame.channels.map (·.id)))
  let band ← readBand frame n data (1 + 2 * n)
  let channels ← (frame.channels.filter (ids.contains ·.id)).mapM (·.start s.steps band frame.baseline)
  let parts ← s.parts frame band channels data
  rule "an MCU of several components has at most 10 squares" (n = 1 || (parts.map fun p => p.across * p.down).sum ≤ 10)
  let units := frame.units channels parts
  let scan : Scan := { toBand := band, parts, progressive := frame.progressive, bits := frame.bits, strict := s.strict }
  let squares ← scan.intervals (if s.interval = 0 then units.length else s.interval) coded units
    (channels.map (·.squares)).toArray
  let channels := channels.zipWith (fun c squares => { c with squares }) squares.toList
  return { frame with channels := frame.channels.map fun c => (channels.find? (·.id = c.id)).getD c }

/- ---- All segments (B.2.1) ---- -/

/-- DNL (B.2.5): the number of lines, if this segment is right behind the first scan.
    A file with it may have 0 in the header of its frame, or even another number. -/
def linesBehind (segments : List Segment) : Option Nat :=
  match segments.dropWhile (·.marker ≠ 0xda) with
  | _ :: s :: _ => if s.marker = 0xdc then (big s.data 0 2).toOption else none
  | _ => none

/-- What changes with a segment. Table B.1 has all markers. -/
def State.next (s : State) (segment : Segment) : Read State := do
  let data := segment.data
  match segment.marker, s.frame with
  | 0xdb, _ => return { s with steps := ← readSteps data 0 s.steps data.size }
  | 0xc4, _ => return { s with codes := ← readCodes data 0 s.codes data.size }
  -- DRI (B.2.4.4)
  | 0xdd, _ => do
    rule "the length of a restart interval has two bytes" (data.size = 2)
    return { s with interval := ← big data 0 2 }
  | 0xc0, none | 0xc1, none | 0xc2, none =>
    return { s with frame := some (← readFrame (segment.marker - 0xc0) s.coded s.lines data) }
  | 0xda, some frame => return { s with frame := some (← s.scan frame data segment.coded), scans := s.scans + 1 }
  -- DNL. It's the same height as in the frame.
  | 0xdc, some _ => do
    rule "the number of lines is right behind the first scan" (s.last = 0xda && s.scans = 1)
    rule "the number of lines has two bytes" (data.size = 2)
    return s
  -- DAC (B.2.4.3) is about arithmetic coding, which other files may mention.
  | 0xcc, _ => return s
  | marker, _ =>
    -- APPn and COM (B.2.4.5, B.2.4.6)
    if 0xe0 ≤ marker && marker ≤ 0xef || marker = 0xfe then return s
    else if marker = 0xc3 || marker = 0xcb then .error (.undefined "lossless JPEG")
    else if marker = 0xc9 || marker = 0xca then .error (.undefined "arithmetic coding")
    else if [0xc5, 0xc6, 0xc7, 0xcd, 0xce, 0xcf, 0xde, 0xdf].contains marker then .error (.undefined "hierarchical JPEG")
    else .error (.damaged "a file has one frame, then its scans, and no unknown segments")

/- ---- Segments of applications ---- -/

/-- The segments in front of the first scan -/
def front (segments : List Segment) : List Segment := segments.takeWhile (·.marker ≠ 0xda)

/-- The segments in front of any scan. Those behind the last one don't matter. -/
def inFront (segments : List Segment) : List Segment :=
  ((segments.reverse.dropWhile (·.marker ≠ 0xda)).drop 1).reverse

/-- The data of the segments APPn that begin with this name, and have at least so
    many bytes -/
def application (segments : List Segment) (n : Nat) (name : List Nat) (least : Nat) : List File :=
  (segments.filter fun s => s.marker = 0xe0 + n && hasAt s.data 0 name && least ≤ s.data.size).map (·.data)

/-- What the components mean. T.81 leaves that to applications. Most programs have
    the rules of libjpeg (jdapimin.c, `default_decompress_parms`): a JFIF file with
    colors has brightness and two differences of colors. Adobe's segment (T.872,
    6.5.3) says whether a file has these, and also that the amounts of ink are
    inverted. It may come between scans, too. Without them, three components are red,
    green and blue if they are named like this.

    Some files break the rules of these segments, and T.81 doesn't say what they mean
    then. We do what libjpeg does: JFIF is right, if it's not true what Adobe's segment
    says. Its last one counts, and any number but 0 is a transform. The version of JFIF
    and its place don't matter. -/
def space (segments : List Segment) (ids : List Nat) : Space :=
  let jfif := !(application (front segments) 0 (ascii "JFIF" ++ [0]) 14).isEmpty
  let adobe := (application (inFront segments) 14 (ascii "Adobe" ++ [0]) 12).getLast?.map fun data => data.get! 11 != 0
  match ids.length, adobe with
  | 1, _ => .gray
  | 3, some transformed => if jfif || transformed then .ycc else .rgb
  | 3, none => if !jfif && ids = ascii "RGB" then .rgb else .ycc
  | _, some transformed => if transformed then .ycck true else .cmyk true
  | _, none => .cmyk false

/-- How to turn the picture, from the first segment with Exif data (Exif 2.32,
    4.7.2). It also counts in a JFIF file, although T.871 has no turned pictures:
    phones and cameras write such files. -/
def orientation (segments : List Segment) : Nat :=
  match application (front segments) 1 (ascii "Exif" ++ [0, 0]) 6 with
  | data :: _ => exifOrientation (data.extract 6 data.size)
  | [] => 1

/-- An ICC profile can be larger than a segment, so it can have several (ICC.1,
    B.4). Each of them has the number of its part, and how many there are. Several
    parts are all in front of the first scan (T.872, 6.5.2). If something is wrong
    with them, the picture has no profile. -/
def profile (segments : List Segment) : Option File := do
  let all (segments : List Segment) := application segments 2 (ascii "ICC_PROFILE" ++ [0]) 14
  let parts := if (all (inFront segments)).length = 1 then all (inFront segments) else all (front segments)
  let count := parts.length
  guard (parts.all fun p => (p.get! 13).toNat = count)
  let ordered ← (List.range count).mapM fun i => parts.find? fun p => (p.get! 12).toNat = i + 1
  let whole : File := ordered.foldl (fun all p => all ++ p.extract 14 p.size) .empty
  guard (0 < whole.size)
  return whole

/- ---- The picture ---- -/

def photo (segments : List Segment) (strict : Bool := false) : Read Photo := do
  let coded := (segments.flatMap fun s => s.coded.map (·.size)).sum
  let s : State ← segments.foldlM (fun s segment => return { (← s.next segment) with last := segment.marker })
    { strict, coded, lines := linesBehind segments }
  let some frame := s.frame | .error (.damaged "a file has a frame")
  -- Some programs see the names R, G and B even in a JFIF file.
  rule "the names of the components are 1, 2 and 3 (T.871, 10)"
    (!strict || frame.channels.map (·.id) = (List.range frame.channels.length).map (· + 1))
  -- If something is missing, decoders may guess it from the squares around.
  rule "a finished picture has all bits of all levels"
    (!strict || frame.channels.all fun c => (List.range 64).all fun k => c.low k = some 0)
  -- Scans may be missing if they only make a progressive picture better.
  let components ← frame.channels.mapM fun c => do
    let some steps := c.steps | .error (.damaged "each component has a scan")
    -- Otherwise, what is known of a first level could be out of range.
    rule "in the end, first levels lack at most 10 bits, or 14 if samples have 12" ((c.low 0).all (· ≤ frame.bits + 2))
    let (w, h) := frame.size c
    return {
      across := c.across, down := c.down, steps := rows steps
      squares := .make w h fun x y => rows (c.squares.at x y)
      refined := rows (.ofFn fun k : Fin 64 => c.refined k) }
  return {
    w := frame.w, h := frame.h, bits := frame.bits
    baseline := frame.baseline, progressive := frame.progressive, scans := s.scans, components
    space := space segments (frame.channels.map (·.id)) }

end Kotsubu.Spec.Jpeg

namespace Kotsubu.Spec

open Jpeg in
/-- What is in a JPEG file, or which rule it breaks -/
def readJpeg (f : File) : Read Movie := do
  let segments ← segments f (← start f) f.size
  let photo ← photo segments
  return {
    kind := .jpeg, w := photo.w, h := photo.h
    steps := [{ place := ⟨0, 0, photo.w, photo.h⟩, image := .photo photo }]
    orientation := orientation segments, profile := profile segments }

end Kotsubu.Spec
