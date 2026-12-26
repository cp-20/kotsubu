import Spec.PngPixels

/-! # Animated PNG files (4.9 and 11.3.6)

An animation is a usual PNG file with a still picture for programs that don't know
animations. An acTL chunk before IDAT says that there are frames. Each has an fcTL
chunk, and then its data. For the first one, that can be the still picture. All
others have fdAT chunks. -/

namespace Kotsubu.Spec.Png

/-- The chunks of an animation: those in front of the first frame, and for each frame
    the data of its fcTL chunk and the chunks up to the next one -/
def byFrame : List Chunk → List Chunk × List (File × List Chunk)
  | [] => ([], [])
  | c :: more =>
    let (front, frames) := byFrame more
    if c.type = "fcTL" then ([], (c.data, front) :: frames) else (c :: front, frames)

/-- The compressed data of a frame (11.3.6.3). Every fdAT chunk starts with its number
    in the sequence. -/
def frameData (chunks : List Chunk) : Read File := do
  rule "only the first frame can have IDAT chunks" (chunks.all (·.type == "fdAT"))
  return chunks.foldl (fun all c => all ++ c.data.extract 4 c.data.size) .empty

/-- A frame, from its fcTL chunk (11.3.6.2) and its data. `still` has the IDAT chunks
    if this is the first frame and has them. -/
def frame (l : Look) (first : Bool) (fctl : File) (chunks : List Chunk) : Read Step := do
  rule "fcTL has 26 bytes" (fctl.size = 26)
  let w ← number fctl 4
  let h ← number fctl 8
  let x ← number fctl 12
  let y ← number fctl 16
  rule "a frame has a width and a height" (w > 0 && h > 0)
  rule "a frame is inside of the picture" (x + w ≤ l.header.w && y + h ≤ l.header.h)
  let numerator ← big fctl 20 2
  let denominator ← big fctl 22 2
  let after ← match ← byte fctl 24 with
    | 0 => pure After.keep
    | 1 => pure After.clear
    -- Nothing was there before the first frame.
    | 2 => pure (if first then After.clear else After.restore)
    | _ => .error (.damaged "there are three ways to dispose of a frame")
  let blend ← byte fctl 25
  rule "there are two ways to blend a frame" (blend ≤ 1)
  let data ← if first && chunks.any (·.type == "IDAT") then do
      rule "the still picture has only IDAT chunks" (chunks.all (·.type == "IDAT"))
      rule "the still picture is as large as all" (w = l.header.w && h = l.header.h)
      pure (join chunks "IDAT")
    else frameData chunks
  return {
    place := { x, y, w, h }
    image := ← l.image w h data
    front := blend = 1
    after
    time := numerator * 1000 / (if denominator = 0 then 100 else denominator) }

/-- All frames, and how often they play. `actl` is the data of the acTL chunk
    (11.3.6.1).

    An animation can have a single frame. Then this is a still picture, but still the
    one in the frame. If anything is wrong with an animation, 13.1 recommends to show
    the still picture. Decoders don't have to do that, and ours says that the file is
    damaged. -/
def animation (l : Look) (chunks : List Chunk) (actl : File) : Read (List Step × Option Nat) := do
  rule "acTL has 8 bytes" (actl.size = 8)
  let frames ← number actl 0
  let plays ← number actl 4
  -- Others can be anywhere, even between the chunks of a frame (4.9.2 and 14.3.2).
  let chunks := chunks.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type
  let numbers ← (chunks.filter (·.type != "IDAT")).mapM fun c => number c.data 0
  rule "the numbers of fcTL and fdAT chunks are 0, 1, 2 and so on" (numbers = List.range numbers.length)
  let (front, parts) := byFrame chunks
  rule "only the still picture is in front of all frames" (front.all (·.type == "IDAT"))
  rule "there are as many frames as acTL says" (frames > 0 && parts.length = frames)
  let steps ← parts.zipIdx.mapM fun ((fctl, chunks), i) => frame l (i = 0) fctl chunks
  return (steps, if plays = 0 then none else some plays)

end Kotsubu.Spec.Png
