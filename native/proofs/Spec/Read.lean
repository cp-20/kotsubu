import Spec.Png
import Spec.Gif
import Spec.Bmp
import Spec.Jpeg
import Spec.Webp

/-! # All formats

The first bytes say which format a file has. -/

namespace Kotsubu.Spec

/-- The kind of a file, if these definitions know it -/
def signature (f : File) : Option Kind :=
  if hasAt f 0 [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] then some .png
  else if (Jpeg.start f).toOption.isSome then some .jpeg
  else if hasAt f 0 (ascii "GIF8") then some .gif
  else if hasAt f 0 (ascii "BM") then some .bmp
  else if hasAt f 0 (ascii "RIFF") && hasAt f 8 (ascii "WEBP") then some .webp
  else none

/-- **What is in a file**, or what is wrong with it -/
def read (f : File) : Read Movie :=
  match signature f with
  | some .png => readPng f
  | some .jpeg => readJpeg f
  | some .gif => readGif f
  | some .bmp => readBmp f
  | some .webp => readWebp f
  | _ => .error (.undefined "TIFF, AVIF, HEIC, SVG, or something else")

end Kotsubu.Spec
