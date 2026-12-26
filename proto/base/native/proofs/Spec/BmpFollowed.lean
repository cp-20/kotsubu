/-! # What native/proofs/memory/bitmap.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Bmp.Followed

structure BitmapLayout where
  start : Nat
  size : Nat
  w : Nat
  h : Nat
  depth : Nat
  compression : Nat
  colors : Nat
  down : Int
  deriving Repr, DecidableEq, Inhabited

structure BitmapField where
  most : Nat
  add : Nat
  factor : Nat
  shift : Nat
  bits : Nat
  deriving Repr, DecidableEq, Inhabited

structure BitmapCursor where
  pos : Nat
  x : Int
  row : Int
  status : Int
  index : Int
  deriving Repr, DecidableEq, Inhabited

structure BitmapRow where
  pos : Nat
  line : Int
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- bitmap_says_word() -/
def bitmapSaysWord (any : Any) (s : State) (data : Nat → Nat) («at» : Nat) (bytes : Nat) : Nat :=
  (((((data «at») + ((256 * (data ((«at» + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((if (bytes == 2) then 0 else ((((65536 * (data ((«at» + 2) % 2 ^ 32))) % 2 ^ 32) + ((if (bytes == 3) then 0 else ((16777216 * (data ((«at» + 3) % 2 ^ 32))) % 2 ^ 32)) : Nat)) % 2 ^ 32)) : Nat)) % 2 ^ 32)

/-- bitmap_says_readable() -/
def bitmapSaysReadable (any : Any) (s : State) (data : Nat → Nat) (length : Nat) : Int :=
  if (decide (length < 26)) then
    0
  else
    let size : Nat := (bitmapSaysWord any s data 14 4)
    ((((((((size == 12) || (size == 40)) || (size == 52)) || (size == 56)) || (size == 108)) || (size == 124)) && (decide (((14 + size) % 2 ^ 32) ≤ length))).toNat : Int)

/-- bitmap_says_layout() -/
def bitmapSaysLayout (any : Any) (s : State) (data : Nat → Nat) : BitmapLayout :=
  let size : Nat := (bitmapSaysWord any s data 14 4)
  let height : Nat := ((if (size == 12) then (bitmapSaysWord any s data 20 2) else (bitmapSaysWord any s data 22 4)) : Nat)
  ({ start := (bitmapSaysWord any s data 10 4), size := size, w := ((if (size == 12) then (bitmapSaysWord any s data 18 2) else (bitmapSaysWord any s data 18 4)) : Nat), h := ((if (decide (height ≥ 2147483648)) then ((0 + (2 ^ 32 - height)) % 2 ^ 32) else height) : Nat), depth := ((if (size == 12) then (bitmapSaysWord any s data 24 2) else (bitmapSaysWord any s data 28 2)) : Nat), compression := ((if (size == 12) then 0 else (bitmapSaysWord any s data 30 4)) : Nat), colors := ((if (size == 12) then 0 else (bitmapSaysWord any s data 46 4)) : Nat), down := ((decide (height ≥ 2147483648)).toNat : Int) } : BitmapLayout)

/-- bitmap_says_depth() -/
def bitmapSaysDepth (any : Any) (s : State) (h : BitmapLayout) : Int :=
  if (h.compression == 0) then
    ((((((h.depth == 1) || (h.depth == 4)) || (h.depth == 8)) || (h.depth == 24)) || ((h.size != 12) && ((h.depth == 16) || (h.depth == 32)))).toNat : Int)
  else
    if ((h.compression == 1) || (h.compression == 2)) then
      (((!(h.down != 0)) && (h.depth == ((if (h.compression == 1) then 8 else 4) : Nat))).toNat : Int)
    else
      ((((h.compression == 3) || (h.compression == 6)) && ((h.depth == 16) || (h.depth == 32))).toNat : Int)

/-- bitmap_says_entry() -/
def bitmapSaysEntry (any : Any) (s : State) (h : BitmapLayout) : Nat :=
  ((if (h.size == 12) then 3 else 4) : Nat)

/-- bitmap_says_entries() -/
def bitmapSaysEntries (any : Any) (s : State) (h : BitmapLayout) : Nat :=
  let all : Nat := ((if (h.depth == 1) then 2 else ((if (h.depth == 4) then 16 else 256) : Nat)) : Nat)
  let some : Nat := ((if ((h.colors == 0) || (decide (h.colors > all))) then all else h.colors) : Nat)
  let room : Nat := ((if (decide (h.start < ((14 + h.size) % 2 ^ 32))) then 0 else (((h.start + (2 ^ 32 - ((14 + h.size) % 2 ^ 32))) % 2 ^ 32) / (bitmapSaysEntry any s h))) : Nat)
  ((if (decide (some < room)) then some else room) : Nat)

/-- bitmap_says_color() -/
def bitmapSaysColor (any : Any) (s : State) (h : BitmapLayout) (data : Nat → Nat) (index : Nat) : Nat :=
  ((4278190080 + ((if (decide (index < (bitmapSaysEntries any s h))) then (bitmapSaysWord any s data ((((14 + h.size) % 2 ^ 32) + ((index * (bitmapSaysEntry any s h)) % 2 ^ 32)) % 2 ^ 32) 3) else 0) : Nat)) % 2 ^ 32)

/-- bitmap_says_alpha() -/
def bitmapSaysAlpha (any : Any) (s : State) (h : BitmapLayout) : Int :=
  (((h.compression == 6) || (decide (h.size ≥ 56))).toNat : Int)

/-- bitmap_says_mask() -/
def bitmapSaysMask (any : Any) (s : State) (h : BitmapLayout) (data : Nat → Nat) (k : Nat) : Nat :=
  if (h.compression == 0) then
    ((if (h.depth == 16) then ((if (k == 0) then 31744 else ((if (k == 1) then 992 else ((if (k == 2) then 31 else 0) : Nat)) : Nat)) : Nat) else ((if (k == 0) then 16711680 else ((if (k == 1) then 65280 else ((if (k == 2) then 255 else 0) : Nat)) : Nat)) : Nat)) : Nat)
  else
    if ((k == 3) && (!((bitmapSaysAlpha any s h) != 0))) then
      0
    else
      ((if (h.depth == 16) then ((bitmapSaysWord any s data ((54 + ((4 * k) % 2 ^ 32)) % 2 ^ 32) 4) % 65536) else (bitmapSaysWord any s data ((54 + ((4 * k) % 2 ^ 32)) % 2 ^ 32) 4)) : Nat)

/-- bitmap_says_single() -/
def bitmapSaysSingle (any : Any) (s : State) (mask : Nat) : Int :=
  ((!((mask &&& ((mask + (mask &&& ((0 + (2 ^ 32 - mask)) % 2 ^ 32))) % 2 ^ 32)) != 0)).toNat : Int)

/-- bitmap_says_colors_fit() -/
def bitmapSaysColorsFit (any : Any) (s : State) (h : BitmapLayout) (data : Nat → Nat) (length : Nat) : Int :=
  if (decide (h.depth ≤ 8)) then
    (((decide ((bitmapSaysEntries any s h) > 0)) && (decide (((((14 + h.size) % 2 ^ 32) + (((bitmapSaysEntries any s h) * (bitmapSaysEntry any s h)) % 2 ^ 32)) % 2 ^ 32) ≤ length))).toNat : Int)
  else
    if (h.compression == 0) then
      1
    else
      (((((((((decide (length ≥ ((if ((bitmapSaysAlpha any s h) != 0) then 70 else 66) : Nat))) && ((bitmapSaysMask any s h data 0) != 0)) && ((bitmapSaysMask any s h data 1) != 0)) && ((bitmapSaysMask any s h data 2) != 0)) && ((bitmapSaysSingle any s (bitmapSaysMask any s h data 0)) != 0)) && ((bitmapSaysSingle any s (bitmapSaysMask any s h data 1)) != 0)) && ((bitmapSaysSingle any s (bitmapSaysMask any s h data 2)) != 0)) && ((bitmapSaysSingle any s (bitmapSaysMask any s h data 3)) != 0)).toNat : Int)

/-- bitmap_says_accepts() -/
def bitmapSaysAccepts (any : Any) (s : State) (data : Nat → Nat) (length : Nat) : Int :=
  if (!((bitmapSaysReadable any s data length) != 0)) then
    0
  else
    let h : BitmapLayout := (bitmapSaysLayout any s data)
    ((((((((decide (h.w ≥ 1)) && (decide (h.w ≤ 8192))) && (decide (h.h ≥ 1))) && (decide (h.h ≤ 8192))) && (decide (((h.w * h.h) % 2 ^ 32) ≤ 4194304))) && ((bitmapSaysDepth any s h) != 0)) && ((bitmapSaysColorsFit any s h data length) != 0)).toNat : Int)

/-- bitmap_says_most() -/
def bitmapSaysMost (any : Any) (s : State) (n : Nat) : Nat :=
  (((((1 <<< n) % 2 ^ 64) + (2 ^ 64 - 1)) % 2 ^ 64) % 2 ^ 32)

/-- bitmap_says_field() -/
def bitmapSaysField (any : Any) (s : State) (low : Nat) (n : Nat) : BitmapField :=
  let bits : Nat := ((if ((n == 3) || (n == 6)) then 12 else ((if (n == 5) then 10 else ((if (n == 7) then 14 else ((if (decide (n < 8)) then 8 else n) : Nat)) : Nat)) : Nat)) : Nat)
  let times : Nat := ((if (n == 1) then 255 else ((if (n == 2) then 85 else ((if (n == 3) then 585 else ((if (n == 4) then 17 else ((if (n == 5) then 33 else ((if (n == 6) then 65 else ((if (n == 7) then 129 else 1) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)
  if (n == 0) then
    ({ most := 0, add := 65025, factor := 0, shift := 0, bits := 8 } : BitmapField)
  else
    ({ most := (bitmapSaysMost any s n), add := ((bitmapSaysMost any s bits) / 2), factor := ((255 * times) % 2 ^ 32), shift := low, bits := bits } : BitmapField)

/-- bitmap_says_level() -/
def bitmapSaysLevel (any : Any) (s : State) (f : BitmapField) (v : Nat) : Nat :=
  let n : Nat := ((((((v >>> f.shift) &&& f.most) * f.factor) % 2 ^ 64) + f.add) % 2 ^ 64)
  ((((((n + (n >>> f.bits)) % 2 ^ 64) + 1) % 2 ^ 64) >>> f.bits) % 2 ^ 32)

/-- bitmap_says_index() -/
def bitmapSaysIndex (any : Any) (s : State) («in» : Nat → Nat) (depth : Nat) (x : Nat) : Nat :=
  let byte : Nat := («in» (((x * depth) % 2 ^ 32) / 8))
  let bit : Nat := (((x * depth) % 2 ^ 32) % 8)
  ((if (depth == 8) then byte else ((if (depth == 4) then ((if (bit == 0) then (byte / 16) else (byte % 16)) : Nat) else ((byte >>> ((7 + (2 ^ 32 - bit)) % 2 ^ 32)) % 2)) : Nat)) : Nat)

/-- bitmap_says_begin() -/
def bitmapSaysBegin (any : Any) (s : State) (start : Nat) (w : Int) (count : Int) : BitmapCursor :=
  ({ pos := start, x := 0, row := (count - w), status := 0, index := (-1) } : BitmapCursor)

/-- bitmap_says_run() -/
def bitmapSaysRun (any : Any) (s : State) (data : Nat → Nat) («at» : Nat) (depth : Int) (k : Nat) : Int :=
  ((if (depth != 4) then (((data (Int.bmod ((((«at» + k) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int) else ((if ((k % 2) == 0) then ((((data (Int.bmod ((((«at» + (k / 2)) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int).tdiv 16) else (Int.tmod (((data (Int.bmod ((((«at» + (k / 2)) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int) 16)) : Int)) : Int)

/-- bitmap_says_step() -/
def bitmapSaysStep (any : Any) (s : State) (now : BitmapCursor) (data : Nat → Nat) (length : Nat) (w : Int) (depth : Int) (watch : Int) : BitmapCursor :=
  let «at» : Nat := now.pos
  if (decide (((«at» + 2) % 2 ^ 64) > length)) then
    ({ pos := «at», x := now.x, row := now.row, status := ((if ((now.row == 0) && (now.x == w)) then 1 else 2) : Int), index := now.index } : BitmapCursor)
  else
    let n : Nat := (data (Int.bmod ((«at» : Nat) : Int) (2 ^ 64)).toNat)
    let v : Nat := (data (Int.bmod ((((«at» + 1) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat)
    if ((n == 0) && (v == 0)) then
      ({ pos := ((«at» + 2) % 2 ^ 64), x := 0, row := (now.row - w), status := 0, index := now.index } : BitmapCursor)
    else
      if ((n == 0) && (v == 1)) then
        ({ pos := ((«at» + 2) % 2 ^ 64), x := now.x, row := now.row, status := 1, index := now.index } : BitmapCursor)
      else
        if ((n == 0) && (v == 2)) then
          if ((decide (((«at» + 4) % 2 ^ 64) > length)) || (decide ((now.x + (((data (Int.bmod ((((«at» + 2) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int)) > w))) then
            ({ pos := ((«at» + 2) % 2 ^ 64), x := now.x, row := now.row, status := 2, index := now.index } : BitmapCursor)
          else
            ({ pos := ((«at» + 4) % 2 ^ 64), x := (now.x + (((data (Int.bmod ((((«at» + 2) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int)), row := (now.row - ((((data (Int.bmod ((((«at» + 3) % 2 ^ 64) : Nat) : Int) (2 ^ 64)).toNat) : Nat) : Int) * w)), status := 0, index := now.index } : BitmapCursor)
        else
          let count : Nat := ((if (n != 0) then n else v) : Nat)
          let used : Nat := ((if (n != 0) then 0 else ((if (depth == 4) then (((v + 1) % 2 ^ 32) / 2) else v) : Nat)) : Nat)
          if (decide (((((«at» + 2) % 2 ^ 64) + used) % 2 ^ 64) > length)) then
            ({ pos := ((«at» + 2) % 2 ^ 64), x := now.x, row := now.row, status := 2, index := now.index } : BitmapCursor)
          else
            let stop : Int := ((if (decide ((now.x + (Int.bmod ((count : Nat) : Int) (2 ^ 32))) < w)) then (now.x + (Int.bmod ((count : Nat) : Int) (2 ^ 32))) else w) : Int)
            let k : Nat := ((watch - (now.row + now.x)) % 2 ^ 32).toNat
            ({ pos := ((((((«at» + 2) % 2 ^ 64) + used) % 2 ^ 64) + (used % 2)) % 2 ^ 64), x := stop, row := now.row, status := 0, index := ((if ((decide ((now.row + now.x) ≤ watch)) && (decide (watch < (now.row + stop)))) then (bitmapSaysRun any s data ((if (n != 0) then ((«at» + 1) % 2 ^ 64) else ((«at» + 2) % 2 ^ 64)) : Nat) depth ((if (n == 0) then k else ((if (depth == 4) then (k % 2) else 0) : Nat)) : Nat)) else now.index) : Int) } : BitmapCursor)

/-- bitmap_says_size() -/
def bitmapSaysSize (any : Any) (s : State) (w : Int) (depth : Int) : Nat :=
  ((((((w % 2 ^ 64).toNat * (depth % 2 ^ 64).toNat) % 2 ^ 64) + 7) % 2 ^ 64) / 8)

/-- bitmap_says_first() -/
def bitmapSaysFirst (any : Any) (s : State) (start : Nat) (w : Int) (h : Int) (up : Int) : BitmapRow :=
  ({ pos := start, line := ((if (up != 0) then ((w * h) - w) else 0) : Int) } : BitmapRow)

/-- bitmap_says_next() -/
def bitmapSaysNext (any : Any) (s : State) (now : BitmapRow) (w : Int) (depth : Int) (up : Int) : BitmapRow :=
  ({ pos := ((now.pos + ((((((bitmapSaysSize any s w depth) + 3) % 2 ^ 64) / 4) * 4) % 2 ^ 64)) % 2 ^ 64), line := ((if (up != 0) then (now.line - w) else (now.line + w)) : Int) } : BitmapRow)

/-- bitmap_says_inside() -/
def bitmapSaysInside (any : Any) (s : State) (now : BitmapRow) (w : Int) (h : Int) : Int :=
  (((decide (now.line ≥ 0)) && (decide (now.line ≤ ((w * h) - w)))).toNat : Int)

end Kotsubu.Spec.Bmp.Followed
