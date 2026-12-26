import Spec.Apng
import Spec.Exif

/-! # PNG files

PngChunks.lean says where to start. -/

namespace Kotsubu.Spec

/-- The orientation in an eXIf chunk (11.3.4.5), which is for the whole canvas. Its data
    shouldn't begin with "Exif" and two zeros, as in JPEG files. But some programs write
    them, and our code skips them.

    An editor may have turned the pixels without changing this chunk. Nobody can tell, so
    browsers always believe it. -/
def Png.orientation (exif : File) : Nat :=
  exifOrientation (if hasAt exif 0 (ascii "Exif" ++ [0, 0]) then exif.extract 6 exif.size else exif)

open Png in
/-- What is in a PNG file -/
def readPng (f : File) : Read Movie := do
  rule "the signature is right (5.2)" (hasAt f 0 [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])
  let chunks ← chunks f f.size 8
  ordered chunks
  let header ← header ((find chunks "IHDR").getD .empty)
  let look ← look header chunks
  let still ← look.image header.w header.h (join chunks "IDAT")
  -- acTL only makes an animation in front of the first IDAT chunk, and the still picture is
  -- only its first frame if there is an fcTL chunk, too (4.9.1).
  let front := chunks.takeWhile (·.type != "IDAT")
  let animated := find front "acTL"
  let (steps, plays) ← match animated with
    | some actl => animation look chunks actl
    | none => pure ([{ place := ⟨0, 0, header.w, header.h⟩, image := still }], some 1)
  return {
    kind := .png
    animated := animated.isSome
    w := header.w
    h := header.h
    steps
    plays
    orientation := ((find chunks "eXIf").map orientation).getD 1
    profile := look.profile
    cover := animated.isSome && (find front "fcTL").isNone }

end Kotsubu.Spec
