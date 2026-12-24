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

/-- The color profile in an iCCP chunk (11.3.2.3), if nothing is wrong with it. A
    profile starts with its size, and also says what it is and which samples it is for
    (ICC.1, 7.2). The checksum of the compressed data doesn't matter: neither libpng nor
    our code looks at it, so browsers use such a profile. -/
def profile (h : Header) (iccp : File) : Option File :=
  let found : Read File := do
    -- A name comes first, with a zero behind it.
    let length := ((List.range 80).find? fun i => hasAt iccp i [0]).getD 0
    rule "the name of a profile has 1 to 79 bytes" (length > 0)
    rule "the compression method of a profile is 0" ((← byte iccp (length + 1)) = 0)
    let (profile, _) ← unchecked iccp (length + 2)
    rule "a profile starts with its size" ((← big profile 0 4) = profile.size)
    rule "a profile has the right signature" (hasAt profile 36 (ascii "acsp"))
    let gray := h.type = .gray ∨ h.type = .grayAlpha
    rule "a profile fits to the type of color" (hasAt profile 16 (ascii (if gray then "GRAY" else "RGB ")))
    return profile
  found.toOption

/-- Does this sRGB chunk have one of the four rendering intents (11.3.2.5)? -/
def standard (srgb : File) : Bool := srgb.size = 1 && srgb.get! 0 ≤ 3

/-- The decoding exponent for a gAMA chunk (11.3.2.2 and 13.13): 1 / (gamma · 2.2).
    2.2 is the exponent of a usual screen, and of the results.

    Decoders may ignore this chunk. Like libpng, our code does so for absurd values, and
    for those which would hardly change the picture: gamma is about 1 / 2.2 there, up to
    5%. 0 is one of the absurd ones. -/
def exponent (gama : File) : Option Rat :=
  match big gama 0 4 with
  | .error _ => none
  | .ok n =>
    let gamma : Rat := n / 100000
    if gama.size ≠ 4 ∨ gamma < 0.01 ∨ gamma > 100 ∨ (0.43182 ≤ gamma ∧ gamma ≤ 0.47847) then none
    else some (1 / (gamma * 2.2))

-- 1 / 2.2 is 45455 (11.3.2.2), and Apple's old screens had 1 / 1.8.
#guard exponent ⟨#[0, 0, 0xb1, 0x8f]⟩ == none
#guard exponent ⟨#[0, 0, 0xd9, 0x04]⟩ == some (1 / (0.55556 * 2.2))

/- ---- All together ---- -/

/-- Everything that says what samples mean -/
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
  let profile := (find chunks "iCCP").bind (profile header)
  -- This order is the one in table 1, except that our code ignores cICP.
  let exponent :=
    if profile.isSome then none
    else if (find chunks "sRGB").any standard then none
    else (find chunks "gAMA").bind exponent
  return { header, palette, transparent := trns.bind (transparent header), profile, exponent }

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

/-- Does a program have to choose between two levels for a sample? Samples with up to 8
    bits stand for whole levels without a gamma: 255 is a multiple of their largest
    value. Those with 16 bits may lose their lower half, or be rounded (13.12). -/
def Look.rounded (l : Look) : Bool := l.header.depth = 16 || l.exponent.isSome

end Kotsubu.Spec.Png
