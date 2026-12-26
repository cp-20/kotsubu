import Spec.Deflate
import Spec.Files
import Spec.PngChunks

/-! # What the samples of PNG files look like

The palette, transparent colors, and chunks about the color space. If something in
an ancillary chunk is wrong, a decoder may handle the whole chunk like an unknown one
(13.2). These definitions do that wherever our code does. -/

namespace Kotsubu.Spec.Png

/- ---- Palettes (11.2.2) and transparency (11.3.1.1) ---- -/

/-- The palette from PLTE, with the alpha values from tRNS. The last colors may have
    none, and are opaque then.

    There can be more colors than indices. That isn't allowed, but libpng and others
    ignore the rest of them. -/
def palette (colors alphas : File) : Read (Array Color) := do
  rule "a palette has 1 to 256 colors with three bytes" (colors.size % 3 = 0 && 3 ≤ colors.size && colors.size ≤ 3 * 256)
  rule "there are no more alpha values than colors" (alphas.size ≤ colors.size / 3)
  return .ofFn fun i : Fin (colors.size / 3) =>
    ⟨colors.get! (3 * i), colors.get! (3 * i + 1), colors.get! (3 * i + 2), if i < alphas.size then alphas.get! i else 255⟩

/-- The samples of those pixels which are transparent in a picture without alpha. tRNS
    has two bytes for each, but only as many bits count as the picture has. Types with
    alpha can't have this chunk, and decoders ignore it there. -/
def transparent (h : Header) (trns : File) : Option (List Nat) :=
  if (h.type = .gray ∨ h.type = .color) ∧ trns.size = 2 * h.type.samples then
    some <| (List.range h.type.samples).map fun k =>
      (256 * (trns.get! (2 * k)).toNat + (trns.get! (2 * k + 1)).toNat) % 2 ^ h.depth
  else none

/- ---- Color spaces (4.3 and 11.3.2) ---- -/

/-- The color profile in an iCCP chunk (11.3.2.3). A profile starts with its size, and also
    says what it is and which samples it is for (ICC.1, 7.2). Behind these 128 bytes, a table has
    12 bytes for each part of it (7.3). Nothing here looks at these parts. The checksum of the
    compressed data doesn't matter: neither libpng nor our code looks at it, so browsers use
    such a profile.

    Many files have a profile that isn't for their type of color, and there are others that don't
    count. Such a chunk is like an unknown one. But if the start says that this is a profile for
    these samples, it has to be complete. The compressed data itself must be right for all profiles,
    also for those that don't count. -/
def profile (h : Header) (iccp : File) : Read (Option File) := do
  -- A name of 1 to 79 bytes comes first, with a zero behind it, and then the method of compression.
  let length := ((List.range 80).find? fun i => hasAt iccp i [0]).getD 0
  if length = 0 ∨ iccp.size ≤ length + 2 ∨ iccp.get! (length + 1) ≠ 0 then return none
  let (profile, _) ← unchecked (iccp.extract (length + 2) iccp.size) 0
  if profile.size < 132 then return none
  let size ← big profile 0 4
  let gray := h.type = .gray ∨ h.type = .grayAlpha
  let counts := hasAt profile 36 (ascii "acsp") && hasAt profile 16 (ascii (if gray then "GRAY" else "RGB ")) &&
    132 + 12 * (← big profile 128 4) ≤ size
  if !counts then return none
  rule "a color profile has the size that it says" (size = profile.size)
  return some profile

/-- Does this sRGB chunk have one of the four rendering intents (11.3.2.5)? -/
def standard (srgb : File) : Bool := srgb.size = 1 && srgb.get! 0 ≤ 3

/-- The decoding exponent for a gAMA chunk (11.3.2.2 and 13.13): 1 / (gamma · 2.2).
    2.2 is the exponent of a usual screen, and of the results.

    The chunk has gamma · 100000 as a whole number. Decoders may ignore it. Like libpng, our
    code does so if gamma is below 0.01 or above 100, and also if it's so close to 1 / 2.2
    that the picture would hardly change: from 0.95 / 2.2 to 1 / (0.95 · 2.2). -/
def exponent (gama : File) : Option Rat :=
  match big gama 0 4 with
  | .error _ => none
  | .ok n =>
    if gama.size = 4 ∧ (1000 ≤ n ∧ n ≤ 43181 ∨ 47848 ≤ n ∧ n ≤ 10000000) then some (100000 / (n * 2.2))
    else none

-- The nearest whole numbers for these limits
#guard [100000 * 0.95 / 2.2, 100000 / (0.95 * 2.2)].map (fun x : Rat => (x + 1 / 2).floor) == [43182, 47847]

-- 1 / 2.2 is 45455 (11.3.2.2), and Apple's old screens had 1 / 1.8.
#guard exponent ⟨#[0, 0, 0xb1, 0x8f]⟩ == none
#guard exponent ⟨#[0, 0, 0xd9, 0x04]⟩ == some (1 / (0.55556 * 2.2))

/- ---- All together ---- -/

/-- Everything that says what samples mean.

    Our code doesn't know the chunks cICP, mDCV and cLLI, so it doesn't promise the right
    colors for HDR pictures, and also shows black as dark gray if a picture has a narrow
    range like videos. If there is a profile, the samples stay as they are: programs that
    show the result apply it. That is also so if it gets lost, because it's for gray
    samples or too large. -/
structure Look where
  header : Header
  palette : Array Color
  transparent : Option (List Nat)
  profile : Option File
  /-- Samples of colors between 0 and 1 get this exponent. -/
  exponent : Option Rat

def look (header : Header) (chunks : List Chunk) : Read Look := do
  let trns := find chunks "tRNS"
  let palette ← match header.type, find chunks "PLTE" with
    | .indexed, some colors => palette colors (trns.getD .empty)
    | .indexed, none => .error (.damaged "there is a palette")
    -- For other types, a palette only has ideas for screens with few colors.
    | _, _ => pure #[]
  let profile ← match find chunks "iCCP" with
    | some iccp => profile header iccp
    | none => pure none
  -- This order is the one in table 1, except that our code ignores cICP.
  let exponent :=
    if profile.isSome then none
    else if (find chunks "sRGB").any standard then none
    else (find chunks "gAMA").bind exponent
  return { header, palette, transparent := trns.bind (transparent header), profile, exponent }

/-- An iCCP chunk with a profile in a block without compression. It has the type of color `space`, says
    that it has `says` bytes, and has `has` of them. -/
private def tagged (space : String) (says has : Nat) : File :=
  let four (n : Nat) := [n / 2 ^ 24 % 256, n / 2 ^ 16 % 256, n / 2 ^ 8 % 256, n % 256]
  let profile := four says ++ .replicate 12 0 ++ ascii space ++ .replicate 16 0 ++ ascii "acsp" ++ .replicate (has - 40) 0
  let stream := [0x78, 1, 1, has % 256, has / 256, 255 - has % 256, 255 - has / 256] ++ profile
  ⟨(([120, 0, 0] ++ stream).map Nat.toUInt8).toArray⟩

/-- What a profile does in a gray picture with a gamma of 1: is the file valid, does the profile count, and does the gamma? -/
private def grayWith (iccp : File) : Option (Bool × Bool) :=
  (look ⟨1, 1, 8, .gray, false⟩ [⟨"gAMA", ⟨#[0, 1, 0x86, 0xa0]⟩⟩, ⟨"iCCP", iccp⟩]).toOption.map fun l => (l.profile.isSome, l.exponent.isSome)

#guard grayWith (tagged "GRAY" 200 200) == some (true, false)
-- A profile for other samples is common. It is ignored, and the gamma counts.
#guard grayWith (tagged "RGB " 200 200) == some (false, true)
-- A profile for gray samples that has another size than it says, or whose data breaks off: the file is damaged.
#guard grayWith (tagged "GRAY" 201 200) == none && grayWith (tagged "GRAY" 199 200) == none
#guard grayWith ((tagged "GRAY" 200 200).extract 0 180) == none

/-- The amount of light for a sample of a color, from 0 to 255 (13.12 and 13.13) -/
def Look.amount (l : Look) (v largest : Nat) : Rat :=
  let x : Rat := v / largest
  255 * (l.exponent.map (power x)).getD x

/-- What a pixel with these samples looks like. `amount` is `l.amount`, or a table with
    its values. -/
def Look.light (l : Look) (amount : (v largest : Nat) → Rat) (samples : List Nat) : Light :=
  let largest := 2 ^ l.header.depth - 1
  let color (v : Nat) := amount v largest
  let alpha (a : Nat) : Rat := a * 255 / largest
  let usual := if l.transparent = some samples then 0 else 255
  match l.header.type, samples with
  | .gray, [y] => let y := color y; (Light.solid y y y).fade usual
  | .color, [r, g, b] => (Light.solid (color r) (color g) (color b)).fade usual
  | .indexed, [i] =>
    match l.palette[i]? with
    | some c => (Light.solid (amount c.r.toNat 255) (amount c.g.toNat 255) (amount c.b.toNat 255)).fade c.a.toNat
    -- No picture should have such an index, but if one does, it is black (13.1).
    | none => .solid 0 0 0
  | .grayAlpha, [y, a] => let y := color y; (Light.solid y y y).fade (alpha a)
  | .colorAlpha, [r, g, b, a] => (Light.solid (color r) (color g) (color b)).fade (alpha a)
  | _, _ => default

end Kotsubu.Spec.Png
