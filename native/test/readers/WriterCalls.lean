import Spec.WriterCallExamples

/-! The arguments of writer-calls.c. These fixtures are specified before
reading its results. No token or header is inferred from those results. -/

open Kotsubu.Spec.Writer
open Kotsubu.Spec.Writer.OutputExamples Kotsubu.Spec.Writer.CallExamples

private def singleton (n : Nat) : Table := [(n, 1)]
private def beginning := low 8 47 ++ low 28 0 ++ low 4 1
private def zeros := low 12 0x111

-- Alternating visible and transparent squares. The last square is visible.
private def alternate : Image :=
  ⟨low 3 0 ++ low 11 (5 + 8 * 15) ++ four, [⟨singleton 15, zero, zero, zero, zero⟩],
    (List.replicate 65 (code 0 15 :: pixel.tail)).flatten⟩

-- Without a search write_start repeats the last color up to 17 entries.
private def colors : List Image := [
  ⟨beginning ++ low 12 (7 + 8 * 16) ++ low 20 0x11111, black.groups, (List.replicate 17 pixel).flatten⟩,
  ⟨low 3 0 ++ low 4 1 ++ zeros ++ low 12 19,
    [⟨zero, zero, zero, zero, [(0, 1), (1, 1)]⟩], pixel⟩]

-- One cache hit at 0, and the unused companion of a symbol over 255.
-- The lengths have symbols 1, 18, 18, 17 and 1. The three internal
-- zero runs have 138, 138 and 3 entries.
private def cache : Image :=
  let lengths := low 5 0 ++ low 3 2 ++ low 3 1 ++ low 3 0 ++ low 3 2 ++ low 4 1 ++ low 2 3 ++
    low 2 1 ++ low 8 254 ++ low 8 254 ++ low 5 3 ++ low 2 1
  let header := beginning ++ low 3 5 ++ low 1 0 ++ low 5 15 ++ low 1 0 ++ lengths ++ four
  ⟨header, [⟨[(0, 1), (280, 1)], zero, zero, zero, zero⟩], [code 0 280]⟩

-- The predictor is 7 everywhere. The first alpha is a difference to 255.
private def predictions : Image :=
  ⟨beginning ++ low 3 5 ++ low 6 (1 + 8 * (9 - 2)) ++ low 1 0 ++ low 11 (5 + 8 * 7) ++ four,
    [⟨singleton 7, zero, zero, zero, zero⟩], code 0 7 :: pixel.tail⟩

private def residuals : Image :=
  ⟨low 3 0 ++ zeros ++ low 4 9 ++ low 4 1, [⟨zero, zero, zero, singleton 1, zero⟩],
    [code 0 0, code 1 0, code 2 0, code 3 1]⟩

private def plain : PlainInput :=
  let bits := predictions.header ++ residuals.header
  ⟨13, true, pack .webp (bits.take 96), ⟨4, 1⟩, [zero, zero, zero, singleton 1].map (number .webp)⟩

-- A row of squares with too many pixels for a single scan. No scan has anything but the ends of
-- its squares, 313 of brightness or 157 of a color: 2 ^ 8 + 57 or 2 ^ 7 + 29.
private def wide : JpegSettings := { coarse with w := 2501, h := 8 }
private def ends (n rest : Nat) : Scan := { ac0 := singleton (16 * n), raw := [16 * n * 256 + rest], tokens := [⟨some (2, 16 * n), ⟨n, rest⟩⟩] }
private def wideScans : List Scan :=
  [{ dc0 := zero, dc1 := zero, raw := (List.replicate 157 (List.replicate 4 0 ++ [32768, 32768])).flatten
     tokens := (List.replicate 157 (List.replicate 4 (code 0 0) ++ [code 1 0, code 1 0])).flatten },
    ends 8 57, ends 7 29, ends 7 29, ends 8 57, { ends 8 57 with raw := [128 * 2 ^ 23 + 57] }]
private def widePixels : ByteArray := ByteArray.mk ((List.replicate (2501 * 8) [(128 : UInt8), 128, 128, 255]).flatten.toArray)
private def wideJpeg := Emission.jpeg_write wide widePixels ⟨widePixels, wide.steps 0, wide.steps 1,
  [313, 157, 157].map fun n => Array.replicate n (Array.replicate 64 0), false⟩ wideScans

-- Gray pictures only have brightness. With a color profile, they have colors, too.
private def profiled (s : JpegSettings) : JpegSettings := { s with profile := ⟨#[7]⟩ }
private def grayScans : List Scan :=
  [{ dc0 := zero, raw := List.replicate 313 0, tokens := List.replicate 313 (code 0 0) },
    ends 8 57, ends 8 57, { ends 8 57 with raw := [128 * 2 ^ 23 + 57] }]
private def again (e : Emission) (settings : JpegSettings → JpegSettings) (gray : Bool) (scans : List Scan → List Scan) : Emission :=
  match e with
  | .jpeg_write s source q all => .jpeg_write (settings s) source { q with gray } (scans all)
  | _ => e

private def cases : List (String × Emission) := [
  ("deflate", compressed),
  ("mask_write", .mask_write 516 1 (Array.replicate 33 10) [palette, alternate]),
  ("vp8l_alpha", raw),
  ("vp8l_alpha_flat", flatAlpha false),
  ("vp8l_alpha_slope", slopeAlpha true),
  ("vp8l_alpha_steep", steepAlpha true),
  ("vp8l_colors", .vp8l_colors blackPixel false colors),
  ("vp8l_colors_search", .vp8l_colors twoPixels true [apart]),
  ("vp8l_any", .vp8l_any blackPixel [cache]),
  ("vp8l_write_plain", .vp8l_write_plain blackPixel plain [predictions, residuals]),
  ("jpeg_write", jpeg), ("jpeg_write_planes", photo), ("jpeg_write_coarse", again coarseJpeg profiled false id),
  ("jpeg_write_wide", again wideJpeg profiled false id),
  ("jpeg_write_gray", again coarseJpeg id true fun _ => [flat]),
  ("jpeg_write_gray_wide", again wideJpeg id true fun _ => grayScans)]

def main : IO Unit := do
  let input ← IO.getStdin
  for (name, request) in cases do
    let line ← input.getLine
    let tag :: fields := line.trimAscii.toString.splitOn " " | throw (IO.userError "missing call")
    unless name = tag do throw (IO.userError s!"expected {name}, got {tag}")
    let some (status :: capacity :: size :: bytes) := fields.mapM String.toNat?
      | throw (IO.userError s!"bad result of {name}")
    unless bytes.all (· < 256) do throw (IO.userError "invalid byte")
    let c : Call := ⟨request, prior, capacity⟩
    let result : Return := ⟨status, size, ⟨(bytes.map Nat.toUInt8).toArray⟩⟩
    unless c.accepts result do
      let payload := result.bytes.extract prior.size size
      let planned := request.planned.toOption.map (·.data)
      throw (IO.userError s!"{name} gave {payload.data}, expected {repr planned}, check {repr (request.check payload)}")
    let changed := result.bytes.data.set! (size - 1) (result.bytes.get! (size - 1) ^^^ 1)
    if c.accepts (reply request.noMemory .empty) || c.accepts { result with size := size - 1 } ||
        c.accepts { result with bytes := ⟨changed⟩ } then
      throw (IO.userError s!"an incorrect return of {name} passed")
  unless (← input.getLine).isEmpty do throw (IO.userError "unexamined call")
  IO.println s!"All {cases.length} emitting calls agree with Lean, including return codes and appended bytes."
