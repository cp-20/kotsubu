import Spec.WriterCopyExamples

/-! # Change an argument, the result or the available room independently -/

namespace Kotsubu.Spec.Writer.CallExamples

open OutputExamples

def prior : File := ⟨#[99, 18]⟩

def call (request : Emission) (room : Nat) : Call := ⟨request, prior, prior.size + room⟩
def reply (status : Nat) (file : File) : Return := ⟨status, prior.size + file.size, prior ++ file⟩

def letterRuns : RunInput := ⟨[65], 1, [], 0, 1⟩
def source : DeflateInput := ⟨2, 1, 0, [.push false ⟨#[65]⟩]⟩
def zip (a : DeflateInput) (r : RunInput) := Emission.deflate a [fixed letter] [r]
def compressed := zip source letterRuns
def complete := reply 1 CopyExamples.zlibLetter

#guard (call compressed 9).accepts complete
#guard (call compressed 99).accepts complete
#guard !(call compressed 9).accepts (reply 0 .empty)
#guard !(call compressed 99).accepts (reply 0 .empty)
#guard !(call compressed 8).accepts complete
#guard (call compressed 8).accepts (reply 0 .empty)
#guard !(call compressed 9).accepts { complete with size := 10 }
#guard !(call compressed 9).accepts { complete with bytes := ⟨complete.bytes.data.set! 0 0⟩ }
#guard !(call compressed 9).accepts { complete with bytes := ⟨complete.bytes.data.set! 10 1⟩ }
#guard !(call (zip { source with rows := [.push false ⟨#[66]⟩] } letterRuns) 9).accepts complete
#guard !(call (zip source { letterRuns with run := 0 }) 9).accepts complete
#guard !(call (.deflate source [fixed letter] []) 9).accepts complete

def blackPixel : Pixels := ⟨1, 1, 1, #[0]⟩
def picture := Emission.vp8l_any blackPixel [black]
#guard (call picture 8).accepts (reply 0 blackFile)
#guard !(call picture 8).accepts (reply 413 .empty)
#guard !(call picture 8).accepts (reply 415 .empty)
#guard (call picture 7).accepts (reply 413 .empty)
#guard !(call (.vp8l_any { blackPixel with bgra := #[1] } [black]) 8).accepts (reply 0 blackFile)
#guard !(call (.vp8l_any { blackPixel with w := 2 } [black]) 8).accepts (reply 0 blackFile)

-- A transparent pixel next to a white one, without a table of colors. Red and blue are zero
-- without their green, so only green and alpha have two values. This needs a search.
def twoPixels : Pixels := ⟨2, 1, 2, #[0, 0xffffffff]⟩
def apart : Image :=
  let both := low 12 (1 + 2 + 16 * 255)
  ⟨low 8 47 ++ low 14 1 ++ low 14 0 ++ low 4 1 ++ low 3 5 ++ low 3 0 ++ both ++ low 4 1 ++ low 4 1 ++ both ++ low 4 1,
    [⟨[(0, 1), (255, 1)], zero, zero, [(0, 1), (255, 1)], zero⟩],
    pixel ++ [code 0 255, code 1 0, code 2 0, code 3 255]⟩
def apartFile : File := (Emission.vp8l_colors twoPixels true [apart]).planned.toOption.getD .empty
#guard (call (.vp8l_colors twoPixels true [apart]) 99).accepts (reply 0 apartFile)
#guard !(call (.vp8l_colors twoPixels false [apart]) 99).accepts (reply 0 apartFile)
#guard !(call (.vp8l_colors { twoPixels with bgra := #[0, 0xfffffffe] } true [apart]) 99).accepts (reply 0 apartFile)

def raw := Emission.vp8l_alpha 1 1 ⟨#[73]⟩ false []
#guard (call raw 2).accepts (reply 0 ⟨#[0, 73]⟩)
#guard !(call raw 2).accepts (reply 0 ⟨#[0, 74]⟩)
#guard !(call raw 2).accepts (reply 0 ⟨#[64, 73]⟩)
#guard !(call raw 2).accepts (reply 413 .empty)

-- Alpha that is a literal and a copy of 63 from the left, with each filter that the encoder can choose. Without one,
-- all values are 1. With the left one, each value is one more than its left one and the one above. With the gradient,
-- there is one row, and each value is 37 more than the last one. Only the first needs no search.
def alphaImage (filter value : Nat) (lengths distances : List Bool) (far : Table) : Image :=
  ⟨low 8 (1 + 4 * filter) ++ low 3 0 ++ lengths ++ low 12 0x111 ++ distances,
    [⟨[(value, 1), (267, 1)], zero, zero, zero, far⟩],
    code 0 value :: pixel.tail ++ [code 0 267 4 14, code 4 1]⟩
-- The lengths of the code are 0, 1, 138 zeros, 127 zeros and 1.
def afterOne := low 5 0 ++ low 3 0 ++ low 3 1 ++ low 3 2 ++ low 3 2 ++ low 4 1 ++ low 2 3 ++
  low 2 1 ++ low 2 3 ++ low 8 254 ++ low 8 232 ++ low 2 3
-- They are 37 zeros, 1, 138 zeros, 91 zeros and 1.
def after37 := low 5 0 ++ low 3 0 ++ low 3 1 ++ low 3 0 ++ low 3 1 ++ low 4 1 ++ low 2 3 ++
  low 8 53 ++ low 1 0 ++ low 8 255 ++ low 8 161 ++ low 1 0
def near := low 12 19
def bothNear : Table := [(0, 1), (1, 1)]
def plane (f : Nat → Nat) : File := ⟨(Array.range 64).map (f · |>.toUInt8)⟩
def flatAlpha (search : Bool) := Emission.vp8l_alpha 8 8 (plane fun _ => 1) search [alphaImage 0 1 afterOne near bothNear]
def slopeAlpha (search : Bool) :=
  Emission.vp8l_alpha 8 8 (plane fun i => 1 + i % 8 + i / 8) search [alphaImage 1 1 afterOne (low 4 9) [(1, 1)]]
def steepAlpha (search : Bool) := Emission.vp8l_alpha 64 1 (plane fun i => 37 * (i + 1)) search [alphaImage 3 37 after37 near bothNear]
def bytesOf (e : Emission) : File := e.planned.toOption.getD .empty
#guard (call (flatAlpha false) 99).accepts (reply 0 (bytesOf (flatAlpha false)))
#guard (call (slopeAlpha true) 99).accepts (reply 0 (bytesOf (slopeAlpha true)))
#guard (call (steepAlpha true) 99).accepts (reply 0 (bytesOf (steepAlpha true)))
#guard !(call (slopeAlpha false) 99).accepts (reply 0 (bytesOf (slopeAlpha true)))
#guard !(call (steepAlpha false) 99).accepts (reply 0 (bytesOf (steepAlpha true)))
#guard !(call (steepAlpha true) 99).accepts (reply 0 (bytesOf (slopeAlpha true)))

-- A changed mask bit remains an error even if the emitted stream and
-- the tables in the record agree perfectly with one another.
def allHidden (v : UInt32) := Emission.mask_write 516 1 (Array.replicate 33 v) [palette, mask]
#guard (call (allHidden 15) 11).accepts (reply 1 (pack .webp maskBits))
#guard !(call (allHidden 14) 11).accepts (reply 1 (pack .webp maskBits))

def settings : JpegSettings := { w := 1, h := 1, quality := 100, progressive := false }
def levels : Levels := List.replicate 3 #[Array.replicate 64 0]
def gray : Scan := {
  dc0 := zero, dc1 := zero, ac0 := zero, ac1 := zero
  raw := [11 * 128, 0, 267 * 128, 256 * 128, 267 * 128, 256 * 128]
  tokens := [code 0 0, code 2 0, code 1 0, code 3 0, code 1 0, code 3 0] }
def grayBytes := ((settings.plan levels).file [gray]).toOption.getD .empty
def bgra : File := ⟨#[128, 128, 128, 255]⟩
def planes : File := ⟨Array.replicate (3 * 16 * 16) 128⟩
def quantized (data : File) : Quantized := ⟨data, settings.steps 0, settings.steps 1, levels, false⟩
def jpeg := Emission.jpeg_write settings bgra (quantized bgra) [gray]
def photo := Emission.jpeg_write_planes settings planes (quantized planes) [gray]
#guard grayBytes.size = 230
-- All four tables are equal in pairs, so colors have those of brightness.
#guard (gray.headers ⟨.everything, 0, 0, 63, 0⟩ false none).map Prod.fst = [0xc4, 0xda]
#guard (gray.headers ⟨.everything, 0, 0, 63, 0⟩ false none).getLast? = some (0xda, [3, 1, 0, 2, 0, 3, 0, 0, 63, 0])
#guard ({ gray with dc1 := [(1, 1)] }.headers ⟨.everything, 0, 0, 63, 0⟩ false none).getLast? = some (0xda, [3, 1, 0, 2, 16, 3, 16, 0, 63, 0])
-- A scan of Cr has no table of its own if that of Cb is equal, right before it, and for the same waves.
def blue : ScanPlan := ⟨.first, 1, 1, 63, 0⟩
def red : ScanPlan := { blue with component := 2 }
def only (symbol : Nat) : Scan := { ac0 := [(symbol, 1)], raw := [], tokens := [] }
#guard (only 0).headers red false (some (only 0, blue)) = [(0xda, [1, 3, 1, 1, 63, 0])]
#guard ((only 0).headers red false (some (only 1, blue))).length = 2
#guard ((only 0).headers red false (some (only 0, { blue with last := 8 }))).length = 2
#guard ((only 0).headers red false none).length = 2
#guard ((only 0).headers blue false (some (only 0, red))).length = 2
#guard (call jpeg 230).accepts (reply 1 grayBytes)
#guard (call photo 230).accepts (reply 1 grayBytes)
#guard !(call photo 230).accepts (reply 0 .empty)
#guard !(call jpeg 230).accepts (reply 1 ⟨grayBytes.data.set! 25 2⟩)
#guard !(call (.jpeg_write { settings with quality := 50 } bgra (quantized bgra) [gray]) 230).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write settings bgra { quantized bgra with levels := [] } [gray]) 230).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write settings ⟨bgra.data.set! 1 0⟩ (quantized bgra) [gray]) 230).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write_planes settings ⟨planes.data.set! 0 0⟩ (quantized planes) [gray]) 230).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write_planes settings (planes.push 0) (quantized planes) [gray]) 230).accepts (reply 1 grayBytes)

-- With quality 80, steps aren't 1, and there are four squares of brightness for one of each color.
-- Such a small picture has a single scan, also in a file that may be progressive.
def coarse : JpegSettings := { settings with quality := 80, progressive := true }
def coarseScan : Scan := { gray with
  raw := (List.replicate 4 [11 * 128, 0]).flatten ++ (List.replicate 2 [267 * 128, 256 * 128]).flatten
  tokens := (List.replicate 4 [code 0 0, code 2 0]).flatten ++ (List.replicate 2 [code 1 0, code 3 0]).flatten }
def coarseJpeg := Emission.jpeg_write coarse bgra ⟨bgra, coarse.steps 0, coarse.steps 1, levels, false⟩ [coarseScan]
def coarseBytes := ((coarse.plan levels).file [coarseScan]).toOption.getD .empty
#guard (call coarseJpeg coarseBytes.size).accepts (reply 1 coarseBytes)
-- The first step, behind both markers, the JFIF header and the head of its segment
#guard !(call coarseJpeg coarseBytes.size).accepts (reply 1 ⟨coarseBytes.data.set! 25 16⟩)
-- The same picture with brightness only. That needs a file that may be progressive, no profile, and no level of a color.
def onlyBright (s : JpegSettings) (levels : Levels := levels) := Emission.jpeg_write s bgra ⟨bgra, s.steps 0, s.steps 1, levels, true⟩ [flat]
def brightBytes := ((coarse.plan levels true).file [flat]).toOption.getD .empty
#guard 0 < brightBytes.size && brightBytes.size + 65 < coarseBytes.size
#guard (call (onlyBright coarse) brightBytes.size).accepts (reply 1 brightBytes)
#guard !(call (onlyBright { coarse with progressive := false }) brightBytes.size).accepts (reply 1 brightBytes)
#guard !(call (onlyBright { coarse with profile := ⟨#[7]⟩ }) brightBytes.size).accepts (reply 1 brightBytes)
#guard !(call (onlyBright coarse [levels[0]!, levels[1]!, #[(Array.replicate 64 0).set! 9 1]]) brightBytes.size).accepts (reply 1 brightBytes)
#guard [(128, 128, 80), (113, 145, 80), (100, 100, 81), (73, 137, 81)].map (fun (w, h, quality) => ({ coarse with w, h, quality }.script).length) = [1, 6, 1, 6]
#guard [(640, 640, 80), (640, 641, 80), (640, 640, 90), (640, 641, 90), (640, 640, 97), (640, 641, 97)].map (fun (w, h, quality) => ({ coarse with w, h, quality }.script).length) = [6, 5, 8, 7, 9, 9]

end Kotsubu.Spec.Writer.CallExamples
