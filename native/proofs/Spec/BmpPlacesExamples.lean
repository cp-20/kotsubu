import Spec.BmpPlaces

/-! # Examples for the statement about bitmaps

The file which the definition sees stays the same when a mistake is planted.
In particular none of the negative tests can pass by damaging that file. -/

namespace Kotsubu.Spec.Bmp.Places.Examples

def numbers (ns : List Nat) : File := ⟨(ns.map UInt8.ofNat).toArray⟩

def low (v : Nat) : List Nat := [v, v / 256, v / 65536, v / 16777216]

def windows (w h bits packing : Nat) (extra pixels : List Nat) (size : Nat := 40) (used : Nat := 0) : File :=
  let start := 54 + extra.length
  numbers <| [66, 77] ++ List.replicate 8 0 ++ low start ++ low size ++ low w ++ low h ++
    [1, 0, bits, 0] ++ low packing ++ List.replicate 12 0 ++ low used ++ low 0 ++ extra ++ pixels

def table : List Nat := [3, 2, 1, 77, 0, 0, 255, 88, 0, 255, 0, 99, 255, 0, 0, 11]

-- A three-byte palette, row padding but none after the last row.
def core : File := numbers <| [66, 77] ++ List.replicate 8 0 ++ low 32 ++ low 12 ++
  [3, 0, 2, 0, 1, 0, 1, 0, 8, 9, 10, 11, 12, 13, 0xa0, 77, 78, 79, 0x40]

def padded := windows 1 2 24 0 [] [2, 3, 4, 99, 5, 6, 7]
def down := windows 1 (2 ^ 32 - 2) 24 0 [] [2, 3, 4, 99, 5, 6, 7]
def four := windows 3 1 4 0 table [0x12, 0x30] (used := 3)
def runs4 := windows 5 3 4 2 table [7, 0x12, 0, 0, 0, 2, 0, 1, 0, 5, 0x23, 0x01, 0x2f]
def runs8 := windows 6 2 8 1 table [0, 3, 0, 1, 2, 99, 3, 3, 0, 0, 0, 2, 2, 0, 1, 1, 0, 1]
def masks := windows 2 1 16 6 ([0xf00, 0xf0, 0xf, 0xf000].flatMap low) [0x23, 0x81, 0xff, 0x0f]
def large := windows 1 1 32 3 ([0xffffffff, 0x7fffffff, 0x80000000, 0].flatMap low) (low 0x80000000) 56

def check (f : File) (reader : Nat → Nat → Option Answer) : Bool :=
  match readBmp f with
  | .error _ => false
  | .ok m => everywhere m.w m.h fun x y => right m x y (reader x y)

#guard [core, padded, down, four, runs4, runs8, masks, large,
  windows 3 1 16 0 [] [0, 0, 33, 4, 0xff, 0x7f],
  windows 1 1 32 0 [] [19, 21, 23, 0],
  windows 1 1 8 1 table [0, 2, 0, 255]].all fun f => check f (read f)

-- Refusing a valid last row, its size, direction, channel order and palette length.
#guard !check padded (fun _ _ => none)
#guard !check padded (fun x y => (read padded x y).map fun (_, h, c) => (2, h, c))
#guard !check down (read padded)
#guard !check core (fun x y => read core ((x + 1) % 3) y)
#guard !check padded (fun x y => (read padded x y).map fun (w, h, c) => (w, h, { c with r := c.b, b := c.r }))
#guard !check four (read (windows 3 1 4 0 table [0x12, 0x30]))
-- Treating skipped pixels as index 0, swapping the two nibbles, losing transparency.
#guard !check runs8 (fun x y => if x = 0 ∧ y = 0 then some (6, 2, ⟨1, 2, 3, 255⟩) else read runs8 x y)
#guard !check runs4 (fun x y => if y = 2 ∧ x < 4 then read runs4 (x ^^^ 1) y else read runs4 x y)
#guard !check masks (fun x y => (read masks x y).map fun (w, h, c) => (w, h, { c with a := 255 }))
#guard !check large (fun _ _ => some (1, 1, ⟨127, 0, 255, 255⟩))

end Kotsubu.Spec.Bmp.Places.Examples
