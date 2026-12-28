import Spec.Jpeg
import Spec.Lossy

/-! # The plan of the JPEG picture

The settings precede the call. The selected script, quantization steps,
sampling, profile and scan selectors do not come from the file. Keep the
quantizer's output separately so the scan writer cannot change a level.
The small one-component examples exercise the same checks without APP0.
The two actual entry points plan three components, or only brightness if
the colors have no levels. -/

namespace Kotsubu.Spec.Writer

inductive Mode where
  | means | first | last | everything
  deriving DecidableEq

structure ScanPlan where
  mode : Mode
  component : Nat
  first : Nat
  last : Nat
  low : Nat
  deriving DecidableEq

def ScanPlan.all (s : ScanPlan) : Bool := s.mode = .means || s.mode = .everything

/-- The selectors say which tables the colors have in a scan of all components: 16 * the one for means + the other one. -/
def ScanPlan.sos (s : ScanPlan) (gray : Bool) (colors : Nat) : List UInt8 :=
  let ids := if s.all then (if gray then [0] else [0, 1, 2]) else [s.component]
  let selector := if s.all then colors.toUInt8 else 1
  let high := if s.mode = .last then s.low + 1 else 0
  [ids.length.toUInt8] ++ (ids.flatMap fun i => [(i + 1).toUInt8, if i = 0 then 0 else selector]) ++
    [s.first.toUInt8, s.last.toUInt8, (16 * high + s.low).toUInt8]

structure JpegSettings where
  w : Nat
  h : Nat
  quality : Nat
  progressive : Bool
  careful : Bool := false
  profile : File := .empty

def JpegSettings.valid (a : JpegSettings) : Bool :=
  1 ≤ a.w && a.w ≤ 8192 && 1 ≤ a.h && a.h ≤ 8192 && 1 ≤ a.quality && a.quality ≤ 100 &&
    a.profile.size ≤ 255 * 65519

/-- MOST_FOR_LAST: up to this many pixels, the last bits of brightness have a scan of their own. -/
def mostForLast : Nat := 640 * 640

/-- choose_script and PLANS with the usual effort, in their order of transmission. -/
def JpegSettings.script (a : JpegSettings) : List ScanPlan :=
  let means : ScanPlan := ⟨.means, 0, 0, 0, 0⟩
  let first (c lo hi bit : Nat) : ScanPlan := ⟨.first, c, lo, hi, bit⟩
  let last (c bit : Nat) : ScanPlan := ⟨.last, c, 1, 63, bit⟩
  let few : Bool := a.w * a.h ≤ mostForLast
  let bit := if few then 1 else 0
  let lasts := if few then [last 0 0] else []
  if oneScan (!a.progressive) a.quality a.w a.h then [⟨.everything, 0, 0, 63, 0⟩]
  else if a.quality < 90 then
    [means, first 0 1 8 bit, first 1 1 63 0, first 2 1 63 0, first 0 9 63 bit] ++ lasts
  else if a.quality < 97 then
    [means, first 0 1 8 bit, first 1 1 8 0, first 2 1 8 0, first 1 9 63 0, first 2 9 63 0,
      first 0 9 63 bit] ++ lasts
  else
    [means, first 0 1 8 2, first 1 1 63 1, first 2 1 63 1, first 0 9 63 2,
      last 0 1, last 1 0, last 2 0, last 0 0]

/-- Table 0 is for brightness, and 1 for colors. -/
def JpegSettings.steps (a : JpegSettings) (table : Nat) : Array Nat := jpegSteps a.quality (table ≠ 0)

/-- One array per component, each with the squares intersecting the
    picture in row order, each square with its 64 levels in rows. -/
abbrev Levels := List (Array (Array Int))

structure JpegPlan where
  settings : JpegSettings
  scans : List ScanPlan
  levels : Levels
  gray : Bool := false
  /-- Only in examples: the file has no APP0. -/
  bare : Bool := false

/-- Decoders show a file with brightness only like one whose colors have no levels. A baseline file
    always has colors, and so has one with a profile. -/
def JpegSettings.mayBeGray (a : JpegSettings) (levels : Levels) : Bool :=
  a.progressive && a.profile.size = 0 && (levels.drop 1).all fun squares => squares.all fun square => square.all (· = 0)

/-- Such a file has the same scans, without those of the colors. -/
def JpegSettings.plan (a : JpegSettings) (levels : Levels) (gray : Bool := false) : JpegPlan :=
  if gray then { settings := a, scans := a.script.filter (·.component = 0), levels := levels.take 1, gray }
  else { settings := a, scans := a.script, levels }

def JpegPlan.progressive (p : JpegPlan) : Bool := p.scans.all (·.mode ≠ .everything)

abbrev Header := Nat × List UInt8

private def profiles (p : File) : List Header :=
  let parts := (p.size + 65518) / 65519
  (List.range parts).map fun i =>
    (0xe2, "ICC_PROFILE".toUTF8.data.toList ++ [0, (i + 1).toUInt8, parts.toUInt8] ++
      (p.extract (65519 * i) (65519 * (i + 1))).data.toList)

/-- write_header uses the steps in the order of the file. -/
def JpegPlan.headers (p : JpegPlan) : List Header :=
  let a := p.settings
  let jfif : Header := (0xe0, [74, 70, 73, 70, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0])
  let tables := if p.gray then [0] else [0, 1]
  let order := (List.range 64).mergeSort fun i j => Jpeg.zigzag[i]! ≤ Jpeg.zigzag[j]!
  let dqt := tables.flatMap fun t =>
    let steps := a.steps t
    t.toUInt8 :: order.map fun i => steps[i]!.toUInt8
  let channels := if p.gray then [1, 1, 17, 0] else [3, 1, if a.quality < 90 then 34 else 17, 0, 2, 17, 1, 3, 17, 1]
  let dimension (n : Nat) := [(n / 256).toUInt8, n.toUInt8]
  let frame := [8] ++ dimension a.h ++ dimension a.w ++ channels.map Nat.toUInt8
  (if p.bare then [] else [jfif]) ++ profiles a.profile ++ [(0xdb, dqt), (if p.progressive then 0xc2 else 0xc0, frame)]

def JpegPlan.agrees (p : JpegPlan) (photo : Photo) : Bool :=
  let a := p.settings
  a.valid && photo.w = a.w && photo.h = a.h && photo.bits = 8 && photo.progressive = p.progressive &&
    photo.space = (if p.gray then .gray else .ycc) &&
    photo.components.map (·.squares.values) = p.levels &&
    photo.components.map (·.steps) = (if p.gray then [a.steps 0] else [a.steps 0, a.steps 1, a.steps 1])

end Kotsubu.Spec.Writer
