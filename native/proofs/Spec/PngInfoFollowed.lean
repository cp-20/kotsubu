/-! # What native/proofs/memory/png-info.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.InfoFollowed

structure PngKnown where
  «at» : Nat
  w : Nat
  h : Nat
  depth : Nat
  type : Nat
  interlaced : Nat
  alpha : Nat
  entries : Nat
  color : Nat
  keyed : Nat
  sample : Nat
  gamma : Nat
  known : Nat
  moving : Nat
  framed : Nat
  profile : Nat
  profileSize : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where
  pngColor : Int
  pngSample : Int
  deriving Inhabited

/-- png_info_refuses_header() -/
def pngInfoRefusesHeader (any : Any) (s : State) (data : Nat → Nat) (n : Nat) : Int :=
  if (((n != 13) || (!((((((((data 9) : Nat) : Int) == 0) || ((((data 9) : Nat) : Int) == 2)) || ((((data 9) : Nat) : Int) == 3)) || ((((data 9) : Nat) : Int) == 4)) || ((((data 9) : Nat) : Int) == 6)))) || (!((((((data 8) : Nat) : Int) == 8) || (((((data 8) : Nat) : Int) == 16) && ((((data 9) : Nat) : Int) != 3))) || ((((((data 9) : Nat) : Int) == 0) || ((((data 9) : Nat) : Int) == 3)) && ((((((data 8) : Nat) : Int) == 1) || ((((data 8) : Nat) : Int) == 2)) || ((((data 8) : Nat) : Int) == 4)))))) then
    422
  else
    let w : Nat := ((((((((16777216 * (data 0)) % 2 ^ 32) + ((65536 * (data 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 2)) % 2 ^ 32)) % 2 ^ 32) + (data 3)) % 2 ^ 32)
    let h : Nat := ((((((((16777216 * (data 4)) % 2 ^ 32) + ((65536 * (data 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 6)) % 2 ^ 32)) % 2 ^ 32) + (data 7)) % 2 ^ 32)
    ((if ((decide (w > 16384)) || (decide (h > 16384))) then 413 else ((if ((!(w != 0)) || (!(h != 0))) then 422 else 0) : Int)) : Int)

/-- png_info_colors() -/
def pngInfoColors (any : Any) (s : State) (depth : Nat) : Nat :=
  ((if (depth == 1) then 2 else ((if (depth == 2) then 4 else ((if (depth == 4) then 16 else ((if (depth == 8) then 256 else 0) : Nat)) : Nat)) : Nat)) : Nat)

/-- png_info_begin() -/
def pngInfoBegin (any : Any) (s : State) (data : Nat → Nat) : PngKnown :=
  let depth : Nat := (data 8)
  let type : Nat := (data 9)
  let entries : Nat := ((if ((type == 0) && (decide (depth < 8))) then (pngInfoColors any s depth) else 0) : Nat)
  let level : Nat := ((((any.pngColor % 2 ^ 32).toNat % 256) * ((if (depth == 1) then 255 else ((if (depth == 2) then 85 else 17) : Nat)) : Nat)) % 2 ^ 32)
  ({ «at» := 33, w := ((((((((16777216 * (data 0)) % 2 ^ 32) + ((65536 * (data 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 2)) % 2 ^ 32)) % 2 ^ 32) + (data 3)) % 2 ^ 32), h := ((((((((16777216 * (data 4)) % 2 ^ 32) + ((65536 * (data 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 6)) % 2 ^ 32)) % 2 ^ 32) + (data 7)) % 2 ^ 32), depth := depth, type := type, interlaced := ((Int.tmod (((data 12) : Nat) : Int) 2) % 2 ^ 32).toNat, alpha := ((if ((type == 4) || (type == 6)) then 1 else 0) : Nat), entries := entries, color := ((if (decide (((any.pngColor % 2 ^ 32).toNat % 256) < entries)) then ((4278190080 + ((65793 * level) % 2 ^ 32)) % 2 ^ 32) else 0) : Nat), keyed := 0, sample := 0, gamma := 0, known := 0, moving := 0, framed := 0, profile := 0, profileSize := 0 } : PngKnown)

/-- png_info_refuses() -/
def pngInfoRefuses (any : Any) (s : State) (name : Nat) (data : Nat → Nat) (n : Nat) : Int :=
  ((if ((name == 1633899596) && ((n != 8) || (((((((((16777216 * (data 0)) % 2 ^ 32) + ((65536 * (data 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 2)) % 2 ^ 32)) % 2 ^ 32) + (data 3)) % 2 ^ 32) != 1))) then 416 else 0) : Int)

/-- png_info_count() -/
def pngInfoCount (any : Any) (s : State) (now : PngKnown) (n : Nat) : Nat :=
  ((if (decide ((n / 3) < (pngInfoColors any s now.depth))) then (n / 3) else (pngInfoColors any s now.depth)) : Nat)

/-- png_info_palette() -/
def pngInfoPalette (any : Any) (s : State) (now : PngKnown) (data : Nat → Nat) (n : Nat) : Nat :=
  ((if (decide (((any.pngColor % 2 ^ 32).toNat % 256) < (pngInfoCount any s now n))) then ((((((4278190080 + ((65536 * (data ((3 * ((any.pngColor % 2 ^ 32).toNat % 256)) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((((3 * ((any.pngColor % 2 ^ 32).toNat % 256)) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + (data ((((3 * ((any.pngColor % 2 ^ 32).toNat % 256)) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32) else 4278190080) : Nat)

/-- png_info_hides() -/
def pngInfoHides (any : Any) (s : State) (now : PngKnown) (n : Nat) : Int :=
  (((!(now.alpha != 0)) && ((if (now.type == 3) then (n != 0) else (n == ((if (now.type == 2) then 6 else 2) : Nat))) : Bool)).toNat : Int)

/-- png_info_level() -/
def pngInfoLevel (any : Any) (s : State) (depth : Nat) (bits : Nat) : Nat :=
  ((if (depth == 1) then (bits % 2) else ((if (depth == 2) then (bits % 4) else (bits % 16)) : Nat)) : Nat)

/-- png_info_hidden() -/
def pngInfoHidden (any : Any) (s : State) (now : PngKnown) (data : Nat → Nat) (n : Nat) : Nat :=
  if (now.type == 3) then
    ((if ((decide (((any.pngColor % 2 ^ 32).toNat % 256) < n)) && (decide (((any.pngColor % 2 ^ 32).toNat % 256) < now.entries))) then (((now.color % 16777216) + ((16777216 * (data ((any.pngColor % 2 ^ 32).toNat % 256))) % 2 ^ 32)) % 2 ^ 32) else now.color) : Nat)
  else
    ((if ((now.entries != 0) && (((any.pngColor % 2 ^ 32).toNat % 256) == (pngInfoLevel any s now.depth (data 1)))) then (now.color % 16777216) else now.color) : Nat)

/-- png_info_key() -/
def pngInfoKey (any : Any) (s : State) (now : PngKnown) (data : Nat → Nat) (n : Nat) : Nat :=
  ((if (decide (((any.pngSample % 2 ^ 32).toNat % 3) < (n / 2))) then ((((if (now.depth == 16) then ((256 * (data ((2 * ((any.pngSample % 2 ^ 32).toNat % 3)) % 2 ^ 32))) % 2 ^ 32) else 0) : Nat) + (data ((((2 * ((any.pngSample % 2 ^ 32).toNat % 3)) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32) else 0) : Nat)

/-- png_info_gamma() -/
def pngInfoGamma (any : Any) (s : State) (gamma : Nat) : Nat :=
  ((if (((decide (gamma ≥ 1000)) && (decide (gamma < 43182))) || ((decide (gamma > 47847)) && (decide (gamma ≤ 10000000)))) then gamma else 0) : Nat)

/-- png_info_chunk() -/
def pngInfoChunk (any : Any) (s : State) (now : PngKnown) (name : Nat) (data : Nat → Nat) (n : Nat) : PngKnown :=
  let palette : Int := (((name == 1347179589) && (now.type == 3)).toNat : Int)
  let hides : Int := (((name == 1951551059) && ((pngInfoHides any s now n) != 0)).toNat : Int)
  let key : Int := ((((hides != 0) && (now.type != 3)) && (!(now.entries != 0))).toNat : Int)
  let profile : Int := (((name == 1766015824) && (!(now.profileSize != 0))).toNat : Int)
  ({ «at» := ((((now.«at» + 12) % 2 ^ 32) + n) % 2 ^ 32), w := now.w, h := now.h, depth := now.depth, type := now.type, interlaced := now.interlaced, alpha := ((if (hides != 0) then 1 else now.alpha) : Nat), entries := ((if (palette != 0) then (pngInfoCount any s now n) else now.entries) : Nat), color := ((if (palette != 0) then (pngInfoPalette any s now data n) else ((if (hides != 0) then (pngInfoHidden any s now data n) else now.color) : Nat)) : Nat), keyed := ((if (key != 0) then 1 else now.keyed) : Nat), sample := ((if (key != 0) then (pngInfoKey any s now data n) else now.sample) : Nat), gamma := ((if ((name == 1732332865) && (n == 4)) then (pngInfoGamma any s ((((((((16777216 * (data 0)) % 2 ^ 32) + ((65536 * (data 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 2)) % 2 ^ 32)) % 2 ^ 32) + (data 3)) % 2 ^ 32)) else now.gamma) : Nat), known := ((if (((name == 1934772034) && (n == 1)) && (decide ((((data 0) : Nat) : Int) ≤ 3))) then 1 else now.known) : Nat), moving := ((if (name == 1633899596) then 1 else now.moving) : Nat), framed := ((if (name == 1717785676) then 1 else now.framed) : Nat), profile := ((if (profile != 0) then ((now.«at» + 8) % 2 ^ 32) else now.profile) : Nat), profileSize := ((if (profile != 0) then n else now.profileSize) : Nat) } : PngKnown)

/-- png_info_compressed() -/
def pngInfoCompressed (any : Any) (s : State) (data : Nat → Nat) (n : Nat) (name : Nat) : Nat :=
  ((if ((((name != 0) && (decide (name < 80))) && (decide (((name + 2) % 2 ^ 32) < n))) && ((((data ((name + 1) % 2 ^ 32)) : Nat) : Int) == 0)) then ((name + 2) % 2 ^ 32) else 0) : Nat)

/-- png_info_profile() -/
def pngInfoProfile (any : Any) (s : State) (color : Int) (start : Nat → Nat) (had : Nat) : Int :=
  if (decide (had < 132)) then
    0
  else
    let size : Nat := ((((((((16777216 * (start 0)) % 2 ^ 32) + ((65536 * (start 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (start 2)) % 2 ^ 32)) % 2 ^ 32) + (start 3)) % 2 ^ 32)
    let space : Nat := ((((((((16777216 * (start 16)) % 2 ^ 32) + ((65536 * (start 17)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (start 18)) % 2 ^ 32)) % 2 ^ 32) + (start 19)) % 2 ^ 32)
    let parts : Nat := ((((((((16777216 * (start 128)) % 2 ^ 32) + ((65536 * (start 129)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (start 130)) % 2 ^ 32)) % 2 ^ 32) + (start 131)) % 2 ^ 32)
    (((((decide (had ≤ size)) && (space == ((if (color != 0) then 1380401696 else 1196573017) : Nat))) && (((((((((16777216 * (start 36)) % 2 ^ 32) + ((65536 * (start 37)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (start 38)) % 2 ^ 32)) % 2 ^ 32) + (start 39)) % 2 ^ 32) == 1633907568)) && (decide (parts ≤ (((size + (2 ^ 32 - 132)) % 2 ^ 32) / 12)))).toNat : Int)

/-- png_info_look() -/
def pngInfoLook (any : Any) (s : State) (chunk : Nat → Nat) (there : Nat) : Int :=
  ((if (((decide (there < 12)) || (decide (((((((((16777216 * (chunk 0)) % 2 ^ 32) + ((65536 * (chunk 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 2)) % 2 ^ 32)) % 2 ^ 32) + (chunk 3)) % 2 ^ 32) > ((there + (2 ^ 32 - 12)) % 2 ^ 32)))) || (((((((((16777216 * (chunk 4)) % 2 ^ 32) + ((65536 * (chunk 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 6)) % 2 ^ 32)) % 2 ^ 32) + (chunk 7)) % 2 ^ 32) == 1229278788)) then 1 else ((if (((((((((16777216 * (chunk 4)) % 2 ^ 32) + ((65536 * (chunk 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 6)) % 2 ^ 32)) % 2 ^ 32) + (chunk 7)) % 2 ^ 32) == 1700284774) then 2 else 0) : Int)) : Int)

/-- png_info_answer() -/
def pngInfoAnswer (any : Any) (s : State) (chunk : Nat → Nat) (there : Nat) (rows : Nat) (broken : Nat) : Int :=
  ((if (((decide (there < 12)) || (decide (((((((((16777216 * (chunk 0)) % 2 ^ 32) + ((65536 * (chunk 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 2)) % 2 ^ 32)) % 2 ^ 32) + (chunk 3)) % 2 ^ 32) > 33554432))) || (decide (((((((((16777216 * (chunk 0)) % 2 ^ 32) + ((65536 * (chunk 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 2)) % 2 ^ 32)) % 2 ^ 32) + (chunk 3)) % 2 ^ 32) > ((there + (2 ^ 32 - 12)) % 2 ^ 32)))) then 422 else ((if (((((((((16777216 * (chunk 4)) % 2 ^ 32) + ((65536 * (chunk 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 6)) % 2 ^ 32)) % 2 ^ 32) + (chunk 7)) % 2 ^ 32) == 1229209940) then ((if (broken != 0) then 422 else (-1)) : Int) else ((if (!(rows != 0)) then 422 else ((if (((((((((16777216 * (chunk 4)) % 2 ^ 32) + ((65536 * (chunk 5)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 6)) % 2 ^ 32)) % 2 ^ 32) + (chunk 7)) % 2 ^ 32) == 1229278788) then 0 else (-1)) : Int)) : Int)) : Int)) : Int)

/-- png_info_ends() -/
def pngInfoEnds (any : Any) (s : State) (now : PngKnown) : Int :=
  ((if ((now.type == 3) && (!(now.entries != 0))) then 422 else ((if ((now.moving != 0) && (!(now.framed != 0))) then 416 else 0) : Int)) : Int)

end Kotsubu.Spec.Png.InfoFollowed
