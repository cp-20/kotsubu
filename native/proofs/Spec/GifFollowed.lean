/-! # What native/proofs/memory/gif.h and gif-canvas.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.GifPlaces.Followed

structure Seen where
  shown : Nat
  below : Nat
  «from» : Nat
  entry : Int
  color : Nat
  read : Nat
  drawn : Nat
  deriving Repr, DecidableEq, Inhabited

structure WalkControl where
  transparent : Int
  after : Int
  delay : Nat
  deriving Repr, DecidableEq, Inhabited

structure Image where
  control : WalkControl
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  interlaced : Int
  table : Nat
  colors : Nat
  bits : Nat
  data : Nat
  deriving Repr, DecidableEq, Inhabited

structure Walk where
  status : Int
  «at» : Nat
  «from» : Nat
  table : Nat
  colors : Nat
  control : WalkControl
  image : Image
  images : Nat
  plays : Nat
  scans : Int
  data : Nat
  size : Nat
  deriving Repr, DecidableEq, Inhabited

def walkUsual : WalkControl := ({ transparent := (-1), after := 1, delay := 10 } : WalkControl)

structure State where
  seen : Seen
  walk : Walk
  deriving Inhabited

structure Any where
  column : Int
  row : Int
  addressOfData : Nat
  deriving Inhabited

/-- seen_begin() -/
def seenBegin (any : Any) (s : State) : State :=
  let s := { s with seen := ({ shown := 0, below := 0, «from» := 0, entry := 0, color := 0, read := 0, drawn := 0 } : Seen) }
  s

/-- walk_has() -/
def walkHas (any : Any) (s : State) (x : Nat) (y : Nat) : Int :=
  (((((decide (s.walk.image.x ≤ x)) && (decide (x < ((s.walk.image.x + s.walk.image.w) % 2 ^ 32)))) && (decide (s.walk.image.y ≤ y))) && (decide (y < ((s.walk.image.y + s.walk.image.h) % 2 ^ 32)))).toNat : Int)

/-- seen_index() -/
def seenIndex (any : Any) (s : State) (indices : Nat → Nat) (data : Nat → Nat) (size : Nat) (rgba : Int) : State :=
  let s := { s with seen.entry := 0 }
  let s := { s with seen.color := (s.seen.entry % 2 ^ 32).toNat }
  if (s.walk.status == 4) then
    s
  else
    let s := { s with seen.read := ((s.seen.read + 1) % 2 ^ 32) }
    if (!((walkHas any s (any.column % 2 ^ 32).toNat (any.row % 2 ^ 32).toNat) != 0)) then
      s
    else
      let s := { s with seen.«from» := ((((288 + ((((if (!(s.walk.image.interlaced != 0)) then (((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) else ((if (((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) % 8) == 0) then ((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) / 8) else ((if (((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) % 8) == 4) then (((((s.walk.image.h + 7) % 2 ^ 32) / 8) + ((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) / 8)) % 2 ^ 32) else ((if (((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) % 4) == 2) then (((((((s.walk.image.h + 7) % 2 ^ 32) / 8) + (((s.walk.image.h + 3) % 2 ^ 32) / 8)) % 2 ^ 32) + ((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) / 4)) % 2 ^ 32) else (((((((((s.walk.image.h + 7) % 2 ^ 32) / 8) + (((s.walk.image.h + 3) % 2 ^ 32) / 8)) % 2 ^ 32) + (((s.walk.image.h + 1) % 2 ^ 32) / 4)) % 2 ^ 32) + ((((any.row % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.y)) % 2 ^ 32) / 2)) % 2 ^ 32)) : Nat)) : Nat)) : Nat)) : Nat) * s.walk.image.w) % 2 ^ 32)) % 2 ^ 32) + (((any.column % 2 ^ 32).toNat + (2 ^ 32 - s.walk.image.x)) % 2 ^ 32)) % 2 ^ 32) }
      let s := { s with seen.entry := (((indices s.seen.«from») : Nat) : Int) }
      let s := { s with seen.color := ((if (s.seen.entry == s.walk.image.control.transparent) then 0 else ((if (decide (s.walk.image.colors ≤ (s.seen.entry % 2 ^ 32).toNat)) then 0 else ((if (s.walk.image.table != 0) then ((((4278190080 + ((256 * ((if (decide (((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (data ((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) + ((if (rgba != 0) then ((((if (decide (((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) < size)) then (data ((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32)) else 0) : Nat) + ((65536 * ((if (decide (((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 2) % 2 ^ 32) < size)) then (data ((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 2) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) else ((((65536 * ((if (decide (((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) < size)) then (data ((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32) + ((if (decide (((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 2) % 2 ^ 32) < size)) then (data ((((s.walk.image.table + ((3 * (s.seen.entry % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 2) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) : Nat)) % 2 ^ 32) else ((if (s.seen.entry != 0) then 4294967295 else 4278190080) : Nat)) : Nat)) : Nat)) : Nat) }
      let s := if ((decide (s.walk.image.bits < 9)) && ((s.seen.entry >>> s.walk.image.bits) != 0)) then
          let s := { s with walk.status := 4 }
          s
        else
          s
      s

/-- gif_says_start() -/
def gifSaysStart (any : Any) (s : State) (f : Nat → Nat) (size : Nat) : State :=
  let packed : Nat := ((if (decide (10 < size)) then (f 10) else 0) : Nat)
  let s := { s with walk := ({ status := 0, «at» := 13, «from» := 0, table := 0, colors := 2, control := walkUsual, image := ({ control := ({ transparent := 0, after := 0, delay := 0 } : WalkControl), x := 0, y := 0, w := 0, h := 0, interlaced := 0, table := 0, colors := 0, bits := 0, data := 0 } : Image), images := 0, plays := 1, scans := 0, data := 0, size := 0 } : Walk) }
  let s := if (decide (packed ≥ 128)) then
      let s := { s with walk.«at» := ((13 + ((3 * ((2 <<< (packed % 8)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32) }
      let s := { s with walk.table := 13 }
      let s := { s with walk.colors := ((2 <<< (packed % 8)) % 2 ^ 32) }
      s
    else
      s
  let s := if (decide (size < s.walk.«at»)) then
      let s := { s with walk.status := 4 }
      s
    else
      s
  s

/-- gif_says_drawn() -/
def gifSaysDrawn (any : Any) (s : State) (inside : Int) (color : Nat) : State :=
  let after : Int := s.walk.image.control.after
  let below : Nat := s.seen.below
  let s := { s with seen.shown := ((if (color != 0) then color else below) : Nat) }
  let s := { s with seen.below := ((if (after == 1) then s.seen.shown else ((if (after == 3) then below else ((if (inside != 0) then 0 else s.seen.shown) : Nat)) : Nat)) : Nat) }
  s

/-- seen_image() -/
def seenImage (any : Any) (s : State) : State :=
  let s := { s with seen.drawn := ((s.seen.drawn + 1) % 2 ^ 32) }
  let s := (gifSaysDrawn any s (walkHas any s (any.column % 2 ^ 32).toNat (any.row % 2 ^ 32).toNat) s.seen.color)
  s

/-- walk_plays() -/
def walkPlays (any : Any) (s : State) (label : Nat → Nat) (rest : Nat) : Int :=
  (((((((((if (decide (0 < rest)) then (label 0) else 0) : Nat) == 255) && (((if (decide (1 < rest)) then (label 1) else 0) : Nat) == 11)) && (decide (13 ≤ rest))) && ((((((label (2 + 9)) : Nat) : Int) == 46) && ((((label (2 + 10)) : Nat) : Int) == 48)) && ((if ((((label (2 + 8)) : Nat) : Int) == 50) then (((((((((((label 2) : Nat) : Int) == 78) && ((((label (2 + 1)) : Nat) : Int) == 69)) && ((((label (2 + 2)) : Nat) : Int) == 84)) && ((((label (2 + 3)) : Nat) : Int) == 83)) && ((((label (2 + 4)) : Nat) : Int) == 67)) && ((((label (2 + 5)) : Nat) : Int) == 65)) && ((((label (2 + 6)) : Nat) : Int) == 80)) && ((((label (2 + 7)) : Nat) : Int) == 69)) else (((((label (2 + 8)) : Nat) : Int) == 49) && (((((((((((label 2) : Nat) : Int) == 65) && ((((label (2 + 1)) : Nat) : Int) == 78)) && ((((label (2 + 2)) : Nat) : Int) == 73)) && ((((label (2 + 3)) : Nat) : Int) == 77)) && ((((label (2 + 4)) : Nat) : Int) == 69)) && ((((label (2 + 5)) : Nat) : Int) == 88)) && ((((label (2 + 6)) : Nat) : Int) == 84)) && ((((label (2 + 7)) : Nat) : Int) == 83)))) : Bool))) && (((if (decide (13 < rest)) then (label 13) else 0) : Nat) == 3)) && (((if (decide (14 < rest)) then (label 14) else 0) : Nat) == 1)).toNat : Int)

/-- gif_says_more() -/
def gifSaysMore (any : Any) (s : State) (f : Nat → Nat) (size : Nat) : State :=
  let i : Nat := s.walk.«at»
  let s := if (decide (size ≤ i)) then
      let s := { s with walk.status := 4 }
      s
    else
      let s := { s with walk.«at» := ((((i + 1) % 2 ^ 32) + (f i)) % 2 ^ 32) }
      s
  s

/-- gif_says_last() -/
def gifSaysLast (any : Any) (s : State) (label : Nat → Nat) (rest : Nat) : State :=
  if ((s.walk.status == 1) && ((walkPlays any s label rest) != 0)) then
    if (decide (rest < 17)) then
      let s := { s with walk.status := 4 }
      s
    else
      let s := { s with walk.plays := ((if (((((if (decide (15 < rest)) then (label 15) else 0) : Nat) + ((256 * ((if (decide (16 < rest)) then (label 16) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) != 0) then ((((((if (decide (15 < rest)) then (label 15) else 0) : Nat) + ((256 * ((if (decide (16 < rest)) then (label 16) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) + 1) % 2 ^ 32) else 0) : Nat) }
      let s := { s with walk.images := ((s.walk.images + (s.walk.status == 2).toNat) % 2 ^ 32) }
      let s := { s with walk.status := 0 }
      let s := { s with walk.«at» := ((s.walk.«at» + 1) % 2 ^ 32) }
      s
  else
    let s := { s with walk.images := ((s.walk.images + (s.walk.status == 2).toNat) % 2 ^ 32) }
    let s := { s with walk.status := 0 }
    let s := { s with walk.«at» := ((s.walk.«at» + 1) % 2 ^ 32) }
    s

/-- gif_says_block() -/
def gifSaysBlock (any : Any) (s : State) (f : Nat → Nat) (size : Nat) : State :=
  let i : Nat := s.walk.«at»
  let s := if (decide (size ≤ i)) then
      let s := { s with walk.status := 4 }
      s
    else
      let s := if ((((f i) : Nat) : Int) == 59) then
          let s := { s with walk.status := 3 }
          s
        else
          let s := if ((((f i) : Nat) : Int) == 33) then
              let label : Nat := ((if (decide (((i + 1) % 2 ^ 32) < size)) then (f ((i + 1) % 2 ^ 32)) else 0) : Nat)
              let packed : Nat := ((if (decide (((i + 3) % 2 ^ 32) < size)) then (f ((i + 3) % 2 ^ 32)) else 0) : Nat)
              let method : Int := (Int.bmod ((((packed / 4) % 8) : Nat) : Int) (2 ^ 32))
              let s := { s with walk.status := 1 }
              let s := { s with walk.«from» := i }
              let s := { s with walk.«at» := ((i + 2) % 2 ^ 32) }
              let s := if (label == 249) then
                  let s := { s with walk.control.transparent := ((if ((packed % 2) != 0) then (Int.bmod ((((if (decide (((i + 6) % 2 ^ 32) < size)) then (f ((i + 6) % 2 ^ 32)) else 0) : Nat) : Nat) : Int) (2 ^ 32)) else (-1)) : Int) }
                  let s := { s with walk.control.after := ((if (method == 2) then 2 else ((if ((method == 3) || (method == 4)) then 3 else 1) : Int)) : Int) }
                  let s := { s with walk.control.delay := ((((if (decide (((i + 4) % 2 ^ 32) < size)) then (f ((i + 4) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 4) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 4) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) }
                  s
                else
                  let s := if (decide (label < 128)) then
                      let s := { s with walk.control := walkUsual }
                      s
                    else
                      s
                  s
              s
            else
              let s := if ((((f i) : Nat) : Int) == 44) then
                  let packed : Nat := ((if (decide (((i + 9) % 2 ^ 32) < size)) then (f ((i + 9) % 2 ^ 32)) else 0) : Nat)
                  let behind : Nat := ((((i + 10) % 2 ^ 32) + ((if (decide (packed ≥ 128)) then ((3 * ((2 <<< (packed % 8)) % 2 ^ 32)) % 2 ^ 32) else 0) : Nat)) % 2 ^ 32)
                  let s := { s with walk.status := 2 }
                  let s := { s with walk.«from» := i }
                  let s := { s with walk.«at» := ((behind + 1) % 2 ^ 32) }
                  let s := { s with walk.image.control := s.walk.control }
                  let s := { s with walk.control := walkUsual }
                  let s := { s with walk.image.x := ((((if (decide (((i + 1) % 2 ^ 32) < size)) then (f ((i + 1) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 1) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 1) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) }
                  let s := { s with walk.image.y := ((((if (decide (((i + 3) % 2 ^ 32) < size)) then (f ((i + 3) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 3) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 3) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) }
                  let s := { s with walk.image.w := ((((if (decide (((i + 5) % 2 ^ 32) < size)) then (f ((i + 5) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 5) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 5) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) }
                  let s := { s with walk.image.h := ((((if (decide (((i + 7) % 2 ^ 32) < size)) then (f ((i + 7) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 7) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 7) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) }
                  let s := { s with walk.image.interlaced := (Int.bmod ((((packed / 64) % 2) : Nat) : Int) (2 ^ 32)) }
                  let s := { s with walk.image.table := ((if (decide (packed ≥ 128)) then ((i + 10) % 2 ^ 32) else s.walk.table) : Nat) }
                  let s := { s with walk.image.colors := ((if (decide (packed ≥ 128)) then ((2 <<< (packed % 8)) % 2 ^ 32) else s.walk.colors) : Nat) }
                  let s := { s with walk.image.bits := ((if (decide (behind < size)) then (f behind) else 0) : Nat) }
                  let s := { s with walk.image.data := ((behind + 1) % 2 ^ 32) }
                  s
                else
                  let s := { s with walk.status := 4 }
                  s
              s
          s
      s
  s

/-- walk_file() -/
def walkFile (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  let s := { s with walk.data := (any.addressOfData % 2 ^ 64) }
  let s := { s with walk.size := size }
  s

/-- walk_begin() -/
def walkBegin (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  let s := (gifSaysStart any s data size)
  let s := (walkFile any s data size)
  s

/-- walk_block() -/
def walkBlock (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  let s := if (s.walk.status == 0) then
      let s := (gifSaysBlock any s data size)
      s
    else
      s
  s

/-- walk_part() -/
def walkPart (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  if (s.walk.status == 4) then
    s
  else
    let s := (gifSaysMore any s data size)
    s

/-- walk_end() -/
def walkEnd (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  if (s.walk.status == 4) then
    s
  else
    let s := if ((decide (size ≤ s.walk.«at»)) || ((data s.walk.«at») != 0)) then
        let s := (gifSaysMore any s data size)
        s
      else
        let s := (gifSaysLast any s data 0)
        s
    s

/-- walk_scan() -/
def walkScan (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  let s := (walkBegin any s data size)
  let s := { s with walk.status := 0 }
  let s := { s with walk.scans := 1 }
  s

/-- walk_end_image() -/
def walkEndImage (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  if (s.walk.status == 4) then
    s
  else
    let s := (gifSaysLast any s data 0)
    s

/-- walk_end_extension() -/
def walkEndExtension (any : Any) (s : State) (label : Nat → Nat) (size : Nat) : State :=
  if (s.walk.status == 4) then
    s
  else
    let s := (gifSaysLast any s label ((((size + (2 ^ 32 - s.walk.«from»)) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32))
    s

/-- gif_says_counts() -/
def gifSaysCounts (any : Any) (s : State) (f : Nat → Nat) (size : Nat) (x : Int) (y : Int) (w : Int) (h : Int) (gone : Int) : Int :=
  let i : Nat := s.walk.«at»
  let across : Nat := ((((if (decide (((i + 5) % 2 ^ 32) < size)) then (f ((i + 5) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 5) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 5) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32)
  let down : Nat := ((((if (decide (((i + 7) % 2 ^ 32) < size)) then (f ((i + 7) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 7) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 7) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32)
  (((if ((across == 0) || (down == 0)) then (((((x == 0) && (y == 0)) && (w == 1)) && (h == 1)) && (gone == 0)) else (((((x == (Int.bmod ((((((if (decide (((i + 1) % 2 ^ 32) < size)) then (f ((i + 1) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 1) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 1) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (y == (Int.bmod ((((((if (decide (((i + 3) % 2 ^ 32) < size)) then (f ((i + 3) % 2 ^ 32)) else 0) : Nat) + ((256 * ((if (decide (((((i + 3) % 2 ^ 32) + 1) % 2 ^ 32) < size)) then (f ((((i + 3) % 2 ^ 32) + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))) && (w == (Int.bmod ((across : Nat) : Int) (2 ^ 32)))) && (h == (Int.bmod ((down : Nat) : Int) (2 ^ 32)))) && ((gone == 0) == (s.walk.control.after == 1)))) : Bool).toNat : Int)

/-- walk_scan_block() -/
def walkScanBlock (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  let s := (walkBlock any s data size)
  let s := if (((s.walk.status == 1) && (((if (decide (((s.walk.«from» + 1) % 2 ^ 32) < size)) then (data ((s.walk.«from» + 1) % 2 ^ 32)) else 0) : Nat) == 249)) && (((if (decide (((s.walk.«from» + 2) % 2 ^ 32) < size)) then (data ((s.walk.«from» + 2) % 2 ^ 32)) else 0) : Nat) == 0)) then
      let s := { s with walk.status := 4 }
      s
    else
      s
  s

end Kotsubu.Spec.GifPlaces.Followed
