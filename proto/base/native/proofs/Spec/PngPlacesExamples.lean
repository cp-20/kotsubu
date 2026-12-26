import Spec.PngPlaces

/-! # Examples for the statements about PNG rows -/

namespace Kotsubu.Spec.Png.Places.Examples

def file (xs : List Nat) : File := ⟨(xs.map UInt8.ofNat).toArray⟩

/-- One stored block, shorter than 256 bytes. -/
def stored (data : File) : File :=
  let sum := Deflate.adler32 data
  file [120, 1, 1, data.size, 0, 255 - data.size, 255] ++ data ++
    file [sum / 2 ^ 24, sum / 2 ^ 16, sum / 256, sum]

/-- An interlaced 5 by 5 picture, the grays 1 to 25. All filters are Up,
    so a previous row from the wrong pass would change the picture. The
    last two bytes are beyond the last pass. -/
def seven := file [
  2, 1,  2, 5,  2, 21, 25,  2, 3, 2, 20,  2, 11, 13, 15,
  2, 2, 4, 2, 10, 10, 2, 10, 10,
  2, 6, 7, 8, 9, 10, 2, 10, 10, 10, 10, 10, 255, 17]

/-- None, Sub, Up, Average and Paeth. Repetitions cross the ring boundary. -/
def plain := file ([0, 3, 6, 9, 1, 3, 3, 3] ++ (List.replicate 8 [2, 0, 0, 0]).flatten ++
  [3, 1, 2, 3, 3, 4, 5, 6, 4, 7, 8, 9, 4, 10, 11, 12])

def pieces (f : File) : List Parts :=
  let b := f.data.toList
  [[b], b.map (fun x => [x]), [[], b.take 1, [], (b.drop 1).take 5, [], b.drop 6, []]]

def tag (r : Pass × Array File) :=
  (r.1.column, r.1.row, r.1.right, r.1.down, r.2.toList.map (·.data.toList))

def bytesRight (s : Layout) (bits : Nat) (data : File) (result : Option (Record × Parts)) : Bool :=
  let ps := passes s.interlaced
  match allRows data s.w s.h bits ps 0, result with
  | .ok all, some (got, rest) =>
    got.map tag == all.map tag && rest.flatten == data.data.toList.drop (used s.w s.h bits ps)
  | _, _ => false

/-- Enumerate the writes, independently of the inverse used by selected. -/
def written (s : Layout) (x y : Nat) : List (Nat × Nat × Nat) :=
  (passes s.interlaced).zipIdx.flatMap fun (p, k) =>
    (List.range (down s.h p)).flatMap fun j =>
      (List.range (across s.w p)).filterMap fun i =>
        if sends s x y p i j then some (k, i, j) else none

def placed (s : Layout) (x y : Nat) (got : List (Nat × Nat × Nat)) : Bool :=
  match (passes s.interlaced).zipIdx.find? (fun (p, _) => p.has x y) with
  | some (p, k) => got == [(k, (x - p.column) / p.right, (y - p.row) / p.down)]
  | none => false

def gray (s : Layout) (bits : Nat) : Look :=
  ⟨⟨s.w, s.h, bits, .gray, s.interlaced⟩, #[], none, none, none⟩

def imageRight (s : Layout) (bits : Nat) (data : File) (result : Option Image) : Bool :=
  match (gray s bits).image s.w s.h (stored data), result with
  | .ok (.pixels want), some (.pixels got) => want.both (· == ·) got
  | _, _ => false

def check (w h bits : Nat) (interlaced : Bool) (data : File) : Bool :=
  [true, false].all fun resizing =>
    let s : Layout := ⟨w, h, interlaced, resizing⟩
    (everywhere w h fun x y => placed s x y (written s x y)) &&
    (pieces data).all fun parts =>
      bytesRight s bits data (scan w h bits (passes interlaced) parts) &&
      imageRight s bits data (read (gray s bits) w h resizing parts)

#guard check 5 5 8 true seven
#guard check 3 14 8 false plain
#guard check 1 1 1 true (file [4, 128])
#guard check 3 1 2 true (file [0, 64, 2, 192, 1, 128])
#guard check 1 4 16 true (file [0, 0, 1, 0, 0, 3, 0, 0, 2, 0, 0, 4])

def small : Layout := ⟨5, 5, true, true⟩

-- Only a prefix was delivered. A missing pixel, unlike the suffix, matters.
def one : Layout := ⟨1, 1, true, true⟩
#guard imageRight one 8 (file [0, 1, 99]) (read (gray one 8) 1 1 true [[0], [], [1]])
#guard !imageRight one 8 (file [0, 1, 99]) (read (gray one 8) 1 1 true [[0]])
#guard imageRight small 8 seven (read (gray small 8) 5 5 true [seven.data.toList.take 36])

-- Lose a byte at a part boundary, reverse the passes, or eat the suffix.
#guard !bytesRight small 8 seven (scan 5 5 8 (passes true) [seven.data.toList.take 3, seven.data.toList.drop 4])
#guard !bytesRight small 8 seven (scan 5 5 8 (passes true).reverse [seven.data.toList])
#guard !bytesRight small 8 seven ((scan 5 5 8 (passes true) [seven.data.toList]).map fun r => (r.1, []))
-- Take an adjacent column or row, drop the unpaired row, or deliver it twice.
#guard !placed small 1 1 (written small 2 1)
#guard !placed small 0 1 (written small 0 0)
#guard !placed small 0 4 []
#guard !placed small 0 4 (written small 0 4 ++ written small 0 4)
-- Start a pass with the last sample of the previous one added to its first.
#guard !imageRight small 8 seven (read (gray small 8) 5 5 true [[2, 1, 2, 6], seven.data.toList.drop 4])

end Kotsubu.Spec.Png.Places.Examples
