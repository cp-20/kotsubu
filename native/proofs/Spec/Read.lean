import Spec.Png
import Spec.Gif
import Spec.Bmp
import Spec.Jpeg
import Spec.Webp

/-! # All formats

The first bytes say which format a file has. -/

namespace Kotsubu.Spec

/-- **What is in a file**, or what is wrong with it -/
def read (f : File) : Read Movie :=
  if hasAt f 0 [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] then readPng f
  else if hasAt f 0 [0xff, 0xd8] then readJpeg f
  else if hasAt f 0 (ascii "GIF8") then readGif f
  else if hasAt f 0 (ascii "BM") then readBmp f
  else if hasAt f 0 (ascii "RIFF") && hasAt f 8 (ascii "WEBP") then readWebp f
  else .error (.undefined "TIFF, AVIF, HEIC, SVG, or something else")

end Kotsubu.Spec
