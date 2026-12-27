/-! # What native/proofs/memory/exif-says.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.ExifFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- exif_says_four() -/
def exifSaysFour (any : Any) (s : State) (p : Nat → Nat) (large : Nat) : Nat :=
  ((if (large != 0) then ((((((((16777216 * (p 0)) % 2 ^ 32) + ((65536 * (p 1)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (p 2)) % 2 ^ 32)) % 2 ^ 32) + (p 3)) % 2 ^ 32) else ((((((((16777216 * (p 3)) % 2 ^ 32) + ((65536 * (p 2)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (p 1)) % 2 ^ 32)) % 2 ^ 32) + (p 0)) % 2 ^ 32)) : Nat)

/-- exif_says_two() -/
def exifSaysTwo (any : Any) (s : State) (p : Nat → Nat) (large : Nat) : Nat :=
  ((if (large != 0) then ((((256 * (p 0)) % 2 ^ 32) + (p 1)) % 2 ^ 32) else ((((256 * (p 1)) % 2 ^ 32) + (p 0)) % 2 ^ 32)) : Nat)

/-- exif_says_skips() -/
def exifSaysSkips (any : Any) (s : State) (data : Nat → Nat) (n : Nat) : Nat :=
  (((if ((((decide (n ≥ 6)) && ((exifSaysFour any s data 1) == 1165519206)) && (!((data 4) != 0))) && (!((data 5) != 0))) then 6 else 0) : Int) % 2 ^ 32).toNat

/-- exif_says_order() -/
def exifSaysOrder (any : Any) (s : State) (data : Nat → Nat) (n : Nat) : Nat :=
  (((if (decide (n < 8)) then 0 else ((if ((exifSaysFour any s data 1) == 1296891946) then 1 else ((if ((exifSaysFour any s data 1) == 1229531648) then 2 else 0) : Int)) : Int)) : Int) % 2 ^ 32).toNat

/-- exif_says_directory() -/
def exifSaysDirectory (any : Any) (s : State) (data : Nat → Nat) (n : Nat) (large : Nat) : Nat :=
  ((if (decide ((exifSaysFour any s (fun «array index» => data (4 + «array index»)) large) ≤ ((n + (2 ^ 32 - 2)) % 2 ^ 32))) then (exifSaysFour any s (fun «array index» => data (4 + «array index»)) large) else n) : Nat)

/-- exif_says_entry() -/
def exifSaysEntry (any : Any) (s : State) (tag : Nat → Nat) (large : Nat) : Nat :=
  let value : Nat := (exifSaysTwo any s (fun «array index» => tag (8 + «array index»)) large)
  ((if ((((exifSaysTwo any s tag large) == 274) && ((exifSaysTwo any s (fun «array index» => tag (2 + «array index»)) large) == 3)) && ((exifSaysFour any s (fun «array index» => tag (4 + «array index»)) large) == 1)) then ((if ((decide (value ≥ 1)) && (decide (value ≤ 8))) then value else 1) : Nat) else 0) : Nat)

end Kotsubu.Spec.ExifFollowed
