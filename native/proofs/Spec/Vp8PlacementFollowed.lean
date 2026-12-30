/-! # What native/proofs/memory/vp8-placement.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.PlacementFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- vp8_says_offsets() -/
def vp8SaysOffsets (any : Any) (s : State) (place : Nat) (color : Nat) (apart : Nat) (stride : Nat) (rowBytes : Nat) (planeBytes : Nat) (x : Nat) (step : Nat) : Nat :=
  ((((place == ((((16 * rowBytes) % 2 ^ 32) + ((16 * x) % 2 ^ 32)) % 2 ^ 32)) && (color == ((((((16 * planeBytes) % 2 ^ 32) + ((4 * rowBytes) % 2 ^ 32)) % 2 ^ 32) + ((8 * x) % 2 ^ 32)) % 2 ^ 32))) && (apart == ((4 * planeBytes) % 2 ^ 32))) && (stride == step)).toNat

/-- vp8_says_room() -/
def vp8SaysRoom (any : Any) (s : State) (pointer : Nat) (place : Nat) (color : Nat) (apart : Nat) (half : Nat) (left : Nat) (above : Nat) : Nat :=
  let stride : Nat := ((2 * half) % 2 ^ 32)
  let start : Nat := ((if (above != 0) then ((4 * stride) % 2 ^ 32) else (((if (left != 0) then 4 else 0) : Int) % 2 ^ 32).toNat) : Nat)
  let other : Nat := ((if (above != 0) then ((4 * half) % 2 ^ 32) else (((if (left != 0) then 4 else 0) : Int) % 2 ^ 32).toNat) : Nat)
  (((((((((decide (half ≥ 16)) && (decide (half ≤ 16384))) && (decide (place ≤ 1073741824))) && (decide (color ≤ 1073741824))) && (decide (apart ≤ 1073741824))) && (decide (place ≥ start))) && (decide (color ≥ ((((((place + ((15 * stride) % 2 ^ 32)) % 2 ^ 32) + 16) % 2 ^ 32) + other) % 2 ^ 32)))) && (decide (apart ≥ ((((((7 * half) % 2 ^ 32) + 8) % 2 ^ 32) + other) % 2 ^ 32)))) && (decide (((((((((pointer + color) % 2 ^ 64) + apart) % 2 ^ 64) + ((7 * half) % 2 ^ 32)) % 2 ^ 64) + 8) % 2 ^ 64) ≤ 4294967296))).toNat

end Kotsubu.Spec.Vp8.PlacementFollowed
