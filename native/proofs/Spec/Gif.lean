import Spec.Files
import Spec.Lzw

/-! # GIF

"Graphics Interchange Format, Version 89a" (CompuServe, 1990). The numbers in
brackets are its sections. Files of version 87a are read in the same way. Every
number has its lowest byte first (appendix D).

First, `blocks` takes a file apart, as in the grammar of appendix B. Then `frames`
says what the blocks show. The document leaves open how to show animations, or
wants what no browser does. All such decisions are in the comments. -/

namespace Kotsubu.Spec
namespace Gif

/- ---- The parts of a file ---- -/

/-- Data in sub-blocks of up to 255 bytes. An empty one ends it (15, 16). Gives
    also the place behind it. There are at most `most` sub-blocks. -/
def subBlocks (f : File) : (most : Nat) → (i : Nat) → Read (List File × Nat)
  | 0, _ => .error (.damaged "a block terminator follows the data")
  | most + 1, i => do
    let size ← byte f i
    if size = 0 then return ([], i + 1)
    let block ← part f (i + 1) size
    let (others, next) ← subBlocks f most (i + 1 + size)
    return (block :: others, next)

/-- The color table behind a descriptor, if the packed fields of this one say that
    it's there, and the place behind it. A color has a byte each for red, green
    and blue (18 and 19, 20 and 21). -/
def colorTable (f : File) (i packed : Nat) : Read (Option (Array Light) × Nat) := do
  if packed < 128 then return (none, i)
  let count := 2 ^ (packed % 8 + 1)
  let table ← part f i (3 * count)
  let value (k : Nat) : Rat := (table.get! k).toNat
  return (some (.ofFn fun c : Fin count => .solid (value (3 * c)) (value (3 * c + 1)) (value (3 * c + 2))),
    i + 3 * count)

/-- An image (20, 21, 22) -/
structure Frame where
  place : Rect
  interlaced : Bool
  /-- Its local color table -/
  colors : Option (Array Light)
  /-- "LZW Minimum Code Size" -/
  bits : Nat
  data : File

/-- The image behind the separator at place i, and the place behind it -/
def image (f : File) (i : Nat) : Read (Frame × Nat) := do
  let place := { x := ← little f (i + 1) 2, y := ← little f (i + 3) 2,
                 w := ← little f (i + 5) 2, h := ← little f (i + 7) 2 }
  let packed ← byte f (i + 9)
  let (colors, i) ← colorTable f (i + 10) packed
  let bits ← byte f i
  let (data, next) ← subBlocks f f.size (i + 1)
  return ({ place, interlaced := packed / 64 % 2 = 1, colors, bits, data := data.foldl (· ++ ·) .empty }, next)

inductive Block where
  | image (frame : Frame)
  /-- An extension (23 to 26), with its sub-blocks -/
  | extension (label : Nat) (data : List File)

/-- All blocks from place i to the trailer (27). There are at most `most`. A file
    without a trailer isn't complete. What is behind it isn't a part of the picture.

    Version 87a let decoders skip other bytes between the blocks. In version 89a
    there are none, and browsers stop at them in all files. -/
def blocks (f : File) : (most : Nat) → (i : Nat) → Read (List Block)
  | 0, _ => .error (.damaged "there is a trailer")
  | most + 1, i => do
    match ← byte f i with
    | 0x3b => return []
    | 0x2c =>
      let (frame, next) ← image f i
      return .image frame :: (← blocks f most next)
    | 0x21 =>
      let label ← byte f (i + 1)
      let (data, next) ← subBlocks f f.size (i + 2)
      return .extension label data :: (← blocks f most next)
    | _ => .error (.damaged "each block is an image, an extension or the trailer")

/- ---- Frames ---- -/

/-- What a graphic control extension says about the next graphic (23). -/
structure Control where
  /-- Pixels with this index don't change the screen. -/
  transparent : Option Nat := none
  after : After := .keep
  /-- "Delay Time", in hundredths of a second. The document doesn't say how long an
      image without this extension stays. Here it's 100 ms, as in browsers and in our
      code. Browsers also show times of 0 and 10 ms like 100 ms. But they do so for
      all formats, and so these times stay as they are. -/
  delay : Nat := 10

/-- "Disposal Method". The document clears a place with the background color of the
    screen. But browsers make it transparent, and animations rely on that. Method 4
    isn't defined. Some programs mean the same as with 3, and browsers know that. -/
def disposal : (method : Nat) → After
  | 2 => .clear
  | 3 | 4 => .restore
  | _ => .keep

/-- This leaves out the "User Input Flag": nobody waits for a key. -/
def control (data : List File) : Read Control := do
  let [d] := data | .error (.damaged "a graphic control extension has one sub-block")
  rule "a graphic control extension has four bytes" (d.size = 4)
  let packed ← byte d 0
  let delay ← little d 1 2
  let index ← byte d 3
  return { transparent := if packed % 2 = 1 then some index else none, after := disposal (packed / 4 % 8), delay }

/-- The rows of an interlaced image, in the order of its data (appendix E): every
    8th row from row 0 on, every 8th from row 4 on, every 4th from row 2 on, and
    every 2nd from row 1 on -/
def interlacedRows (h : Nat) : List Nat :=
  [(8, 0), (8, 4), (4, 2), (2, 1)].flatMap fun (step, first) =>
    (List.range h).filter fun row => row % step = first

#guard interlacedRows 20 = [0, 8, 16, 4, 12, 2, 6, 10, 14, 18, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19]

/-- An image on a screen with this size and this global color table -/
def Frame.step (frame : Frame) (w h : Nat) (table : Array Light) (c : Control) : Read Step := do
  let place := frame.place
  let time : Rat := 10 * c.delay
  -- Section 20.a demands this. Programs show other images, too, but some cut them
  -- off, and some make the screen larger.
  rule "each image fits on the logical screen" (place.x + place.w ≤ w && place.y + place.h ≤ h)
  let indices ← lzw frame.bits frame.data (place.w * place.h)
  -- The document says nothing about images without any pixels. Some encoders write
  -- them for a pause, and so they only take their time here. Every step has a place,
  -- so a transparent pixel stands for them. That changes nothing, either.
  if indices.isEmpty then
    return { place := ⟨0, 0, 1, 1⟩, image := .pixels (.make 1 1 fun _ _ => default), front := true, time }
  let colors := frame.colors.getD table
  -- Decoders disagree about other indices (22.a forbids them). Only the
  -- transparent one doesn't need a color.
  rule "each index has a color" (indices.all fun index => index < colors.size || some index == c.transparent)
  let rows := if frame.interlaced then interlacedRows place.h else .range place.h
  let pixels := .make place.w place.h fun x y =>
    let index := indices[rows.idxOf y * place.w + x]!
    if some index == c.transparent then default else colors[index]!
  return { place, image := .pixels pixels, front := true, after := c.after, time }

/-- What blocks show, one after the other. `c` is the graphic control extension
    that waits for a graphic: "at most one [...] may precede a graphic rendering
    block" (23.a), and programs disagree which one of two counts. It's for this
    graphic only, and other extensions may be between them (23.d).

    A plain text extension is such a graphic, too, and so are all labels below 0x80
    (12). Its text isn't drawn: the font is up to the decoder (25.e), and browsers
    leave it out. But its control extension isn't for the next image. -/
def frames (w h : Nat) (table : Array Light) : (c : Option Control) → List Block → Read (List Step)
  | _, [] => return []
  | c, .image frame :: others => do
    return (← frame.step w h table (c.getD {})) :: (← frames w h table none others)
  | c, .extension 0xf9 data :: others => do
    rule "a graphic has at most one graphic control extension" c.isNone
    frames w h table (some (← control data)) others
  | c, .extension label _ :: others => frames w h table (if label < 0x80 then none else c) others

/- ---- Animations ---- -/

/-- The number in the application extension (26) of Netscape Navigator 2.0, which
    all browsers know. Its second sub-block has the number 1 and two bytes. -/
def loops : Block → Option Nat
  | .extension 0xff (name :: data :: _) =>
    if [ascii "NETSCAPE2.0", ascii "ANIMEXTS1.0"].any (fun known => name.size = 11 && hasAt name 0 known) &&
        data.size = 3 && hasAt data 0 [1]
      then (little data 1 2).toOption else none
  | _ => none

/-- The number says how often an animation starts again after it was shown. So it's
    shown once more, as in browsers, and 0 is for ever. If there are more of these
    extensions, the last one counts. -/
def plays (blocks : List Block) : Option Nat :=
  match (blocks.filterMap loops).getLast? with
  | none => some 1
  | some 0 => none
  | some n => some (n + 1)

end Gif

/-- A file with at least one image. Its size is that of the logical screen (18). The
    background color, the shape of the pixels and the order of the colors, which
    are there too, don't change what browsers show. A color profile in an
    application extension doesn't, either. -/
def readGif (f : File) : Read Movie := do
  rule "the version is 87a or 89a" (hasAt f 0 (ascii "GIF87a") || hasAt f 0 (ascii "GIF89a"))
  let w ← little f 6 2
  let h ← little f 8 2
  -- A screen without a size shows nothing. Browsers take the size of the first
  -- image for such files, but the document has no rule for that.
  rule "the logical screen has a width and a height" (0 < w && 0 < h)
  let (table, i) ← Gif.colorTable f 13 (← byte f 10)
  let blocks ← Gif.blocks f f.size i
  -- Without any color table, "the decoder is free to use [...] a table of its own",
  -- which should begin with black and white (11). The rest of ours is transparent.
  let own := #[.solid 0 0 0, .solid 255 255 255] ++ .replicate 254 default
  let steps ← Gif.frames w h (table.getD own) none blocks
  -- The grammar also allows files with only texts, or without anything.
  supported "GIF without an image" (0 < steps.length)
  return { kind := .gif, w, h, steps, plays := Gif.plays blocks }

end Kotsubu.Spec
