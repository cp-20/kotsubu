import Spec.Vp8l

/-! # The alpha of lossy WebP pictures

RFC 9649, 2.7.1.2. VP8 has no alpha, so a chunk of its own has it: a byte that
describes the rest, and then a value for each pixel. -/

namespace Kotsubu.Spec.Alpha

/-- The prediction for the next value of a picture with w columns, if these are
    all values before it. In the first row it's always the value on the left, and
    in the first column the one above. -/
def predictor (w filteringMethod : Nat) (done : Array UInt8) : UInt8 :=
  let i := done.size
  let A := done[i - 1]!
  let B := done[i - w]!
  let C := done[i - w - 1]!
  if filteringMethod = 0 ∨ i = 0 then 0
  else if i < w then A
  else if i % w = 0 then B
  else match filteringMethod with
  | 1 => A
  | 2 => B
  | _ => Vp8l.clampByte (A.toNat + B.toNat - C.toNat)

/-- Add each value to its prediction. Only the lowest 8 bits stay. -/
def unfilter (filteringMethod : Nat) (g : Grid UInt8) : Grid UInt8 :=
  let done := g.values.foldl (init := #[]) fun done value => done.push (predictor g.w filteringMethod done + value)
  .make g.w g.h fun x y => done[y * g.w + x]!

end Kotsubu.Spec.Alpha

namespace Kotsubu.Spec

/-- The alpha of a picture of this size, from the data of its ALPH chunk.
    Compressed data is a lossless picture without a header, whose green component
    is the alpha. Decoders ignore what follows behind the last value.

    A decoder doesn't have to use the bits that name the preprocessing, whatever
    they say, and it has to ignore the two highest bits. -/
def readAlpha (w h : Nat) (f : File) : Read (Grid UInt8) := do
  let head ← byte f 0
  let compressionMethod := head % 4
  let filteringMethod := head / 4 % 4
  let values ← match compressionMethod with
    | 0 => do
      let raw ← part f 1 (w * h)
      pure (.make w h fun x y => raw.get! (y * w + x))
    | 1 => do
      let (p, _) ← Vp8l.readImageStream w h f 8
      pure (p.map (·.g))
    | _ => .error (.damaged "alpha is raw, or compressed like a lossless picture")
  return Alpha.unfilter filteringMethod values

end Kotsubu.Spec
