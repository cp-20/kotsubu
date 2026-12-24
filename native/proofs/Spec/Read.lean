import Spec.Png
import Spec.Gif
import Spec.Bmp
import Spec.Jpeg
import Spec.Webp

/-! # All formats

The first bytes say which format a file has. -/

namespace Kotsubu.Spec

/-- AVIF and HEIC files begin with a box of type "ftyp", which lists their brands: the major
    one, a version, and then all others (ISO/IEC 14496-12, 4.3). One of them says how the
    pictures are compressed. Programs only look at the first 4096 bytes. -/
def brand (f : File) : Option Kind :=
  let stop := min 4096 (min f.size ((big f 0 4).toOption.getD 0))
  let places := (List.range 1022).map (8 + 4 * ·) |>.filter fun i => i ≠ 12 && i + 4 ≤ stop
  let has (names : List String) : Bool := places.any fun i => names.any fun name => hasAt f i (ascii name)
  if f.size < 16 || !hasAt f 4 (ascii "ftyp") then none
  else if has ["avif", "avis"] then some .avif
  else if has ["heic", "heix", "hevc", "hevx", "mif1"] then some .heic
  else none

/-- The kind of a file, from its first bytes. SVG files are texts, which have no such mark. -/
def signature (f : File) : Option Kind :=
  let starts (bytes : List Nat) : Bool := hasAt f 0 bytes
  if starts (ascii "BM") then some .bmp
  else if (Jpeg.start f).toOption.any fun next => hasAt f next [0xff] then some .jpeg
  else if starts [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] then some .png
  else if starts (ascii "GIF87a") || starts (ascii "GIF89a") then some .gif
  else if starts (ascii "RIFF") && hasAt f 8 (ascii "WEBP") then some .webp
  -- The number 42 behind the order of the bytes, or 43 for files with more than 4 GiB
  else if [ascii "II" ++ [42, 0], ascii "MM" ++ [0, 42], ascii "II" ++ [43, 0], ascii "MM" ++ [0, 43]].any starts then some .tiff
  else brand f

#guard signature ⟨#[0xff, 0xd8, 0xff]⟩ = some .jpeg && signature ⟨#[0xff, 0xd8, 0]⟩ = none
#guard signature "GIF88a".toUTF8 = none && signature "II*".toUTF8 = none && signature .empty = none
-- An AVIF file can have the major brand of all HEIF files.
#guard signature (⟨#[0, 0, 0, 24]⟩ ++ "ftypmif1    mif1avif".toUTF8) = some .avif
#guard signature (⟨#[0, 0, 0, 20]⟩ ++ "ftypmif1    mif1avif".toUTF8) = some .heic
#guard signature (⟨#[0, 0, 0, 20]⟩ ++ "ftypisomavifiso2".toUTF8) = none

/-- **What is in a file**, or what is wrong with it -/
def read (f : File) : Read Movie :=
  match signature f with
  | some .png => readPng f
  | some .jpeg => readJpeg f
  | some .gif => readGif f
  | some .bmp => readBmp f
  | some .webp => readWebp f
  | _ => .error (.undefined "TIFF, AVIF, HEIC and SVG files")

end Kotsubu.Spec
