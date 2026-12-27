/-! # What native/proofs/memory/png-row.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.RowFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- png_row_restored() -/
def pngRowRestored (any : Any) (s : State) (filter : Int) (raw : Nat) (left : Int) (up : Int) (corner : Int) : Nat :=
  (((raw + (((if (filter == 0) then 0 else ((if (filter == 1) then left else ((if (filter == 2) then up else ((if (filter == 3) then ((left + up).tdiv 2) else ((if ((decide (((if (decide (up < corner)) then (corner - up) else (up - corner)) : Int) ≤ ((if (decide (left < corner)) then (corner - left) else (left - corner)) : Int))) && (decide (((if (decide (up < corner)) then (corner - up) else (up - corner)) : Int) ≤ ((if (decide ((left + up) < (2 * corner))) then ((2 * corner) - (left + up)) else ((left + up) - (2 * corner))) : Int)))) then left else ((if (decide (((if (decide (left < corner)) then (corner - left) else (left - corner)) : Int) ≤ ((if (decide ((left + up) < (2 * corner))) then ((2 * corner) - (left + up)) else ((left + up) - (2 * corner))) : Int))) then up else corner) : Int)) : Int)) : Int)) : Int)) : Int)) : Int) % 2 ^ 32).toNat) % 2 ^ 32) % 256)

/-- png_row_place() -/
def pngRowPlace (any : Any) (s : State) (depth : Nat) (x : Nat) : Nat :=
  ((if (depth == 8) then x else ((if (depth == 4) then (x / 2) else ((if (depth == 2) then (x / 4) else (x / 8)) : Nat)) : Nat)) : Nat)

/-- png_row_index() -/
def pngRowIndex (any : Any) (s : State) (depth : Nat) (byte : Nat) (x : Nat) : Nat :=
  ((if (depth == 8) then byte else ((if (depth == 4) then ((byte >>> ((4 + (2 ^ 32 - (((x % 2) * 4) % 2 ^ 32))) % 2 ^ 32)) &&& 15) else ((if (depth == 2) then ((byte >>> ((6 + (2 ^ 32 - (((x % 4) * 2) % 2 ^ 32))) % 2 ^ 32)) &&& 3) else ((byte >>> ((7 + (2 ^ 32 - (x % 8))) % 2 ^ 32)) &&& 1)) : Nat)) : Nat)) : Nat)

/-- png_row_which() -/
def pngRowWhich (any : Any) (s : State) (type : Nat) (channel : Nat) : Nat :=
  ((if (channel == 3) then ((((if (type == 2) then 3 else ((if (type == 4) then 2 else ((if (type == 6) then 4 else 1) : Int)) : Int)) : Int) - 1) % 2 ^ 32).toNat else ((if ((type &&& 2) != 0) then ((2 + (2 ^ 32 - channel)) % 2 ^ 32) else 0) : Nat)) : Nat)

/-- png_row_level() -/
def pngRowLevel (any : Any) (s : State) (depth : Nat) (v : Nat) : Nat :=
  ((if (depth == 16) then (((v + 128) % 2 ^ 32) / 257) else v) : Nat)

end Kotsubu.Spec.Png.RowFollowed
