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

def raw := Emission.vp8l_alpha 1 1 ⟨#[73]⟩ false []
#guard (call raw 2).accepts (reply 0 ⟨#[0, 73]⟩)
#guard !(call raw 2).accepts (reply 0 ⟨#[0, 74]⟩)
#guard !(call raw 2).accepts (reply 0 ⟨#[64, 73]⟩)
#guard !(call raw 2).accepts (reply 413 .empty)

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
def quantized (data : File) : Quantized := ⟨data, settings.steps 0, settings.steps 1, levels⟩
def jpeg := Emission.jpeg_write settings bgra (quantized bgra) [gray]
def photo := Emission.jpeg_write_planes settings planes (quantized planes) [gray]
#guard grayBytes.size = 266
#guard (call jpeg 266).accepts (reply 1 grayBytes)
#guard (call photo 266).accepts (reply 1 grayBytes)
#guard !(call photo 266).accepts (reply 0 .empty)
#guard !(call jpeg 266).accepts (reply 1 ⟨grayBytes.data.set! 25 2⟩)
#guard !(call (.jpeg_write { settings with quality := 50 } bgra (quantized bgra) [gray]) 266).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write settings bgra { quantized bgra with levels := [] } [gray]) 266).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write settings ⟨bgra.data.set! 1 0⟩ (quantized bgra) [gray]) 266).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write_planes settings ⟨planes.data.set! 0 0⟩ (quantized planes) [gray]) 266).accepts (reply 1 grayBytes)
#guard !(call (.jpeg_write_planes settings (planes.push 0) (quantized planes) [gray]) 266).accepts (reply 1 grayBytes)

end Kotsubu.Spec.Writer.CallExamples
