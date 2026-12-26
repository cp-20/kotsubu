/-! # What native/proofs/memory/png-says.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.Followed

structure PngPass where
  row : Nat
  column : Nat
  down : Nat
  right : Nat
  deriving Repr, DecidableEq, Inhabited

structure PngSteps where
  pass : Nat
  left : Nat
  stride : Nat
  row : Nat
  out : Nat
  gone : Nat
  y : Nat
  newest : Nat
  waiting : Nat
  again : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where
  pngByte : Int
  pngPlace : Int
  deriving Inhabited

/-- png_says_pass() -/
def pngSaysPass (any : Any) (s : State) (pass : Nat) : PngPass :=
  ({ row := ((if (pass == 2) then 4 else ((if (pass == 4) then 2 else ((if (pass == 6) then 1 else 0) : Nat)) : Nat)) : Nat), column := ((if (pass == 1) then 4 else ((if (pass == 3) then 2 else ((if (pass == 5) then 1 else 0) : Nat)) : Nat)) : Nat), down := ((if (decide (pass < 3)) then 8 else ((if (decide (pass < 5)) then 4 else 2) : Nat)) : Nat), right := ((if (decide (pass < 2)) then 8 else ((if (decide (pass < 4)) then 4 else ((if (decide (pass < 6)) then 2 else 1) : Nat)) : Nat)) : Nat) } : PngPass)

/-- png_says_count() -/
def pngSaysCount (any : Any) (s : State) (total : Nat) (first : Nat) (step : Nat) : Nat :=
  (((((((total + step) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32) + (2 ^ 32 - first)) % 2 ^ 32) / step)

/-- png_says_stride() -/
def pngSaysStride (any : Any) (s : State) (depth : Int) (step : Int) (n : Nat) : Nat :=
  if (decide (depth < 8)) then
    ((1 + (((((if (depth == 1) then n else ((if (depth == 2) then ((2 * n) % 2 ^ 32) else ((4 * n) % 2 ^ 32)) : Nat)) : Nat) + 7) % 2 ^ 32) / 8)) % 2 ^ 32)
  else
    ((1 + ((if (step == 1) then n else ((if (step == 2) then ((2 * n) % 2 ^ 32) else ((if (step == 3) then ((3 * n) % 2 ^ 32) else ((if (step == 4) then ((4 * n) % 2 ^ 32) else ((if (step == 6) then ((6 * n) % 2 ^ 32) else ((8 * n) % 2 ^ 32)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) % 2 ^ 32)

/-- png_says_start() -/
def pngSaysStart (any : Any) (s : State) (w : Nat) (h : Nat) (depth : Int) (step : Int) (interlaced : Int) : PngSteps :=
  let columns : Nat := ((if (interlaced != 0) then (pngSaysCount any s w 0 8) else w) : Nat)
  let lines : Nat := ((if (interlaced != 0) then (pngSaysCount any s h 0 8) else h) : Nat)
  let stride : Nat := (pngSaysStride any s depth step columns)
  ({ pass := ((if (interlaced != 0) then 0 else 6) : Nat), left := ((((lines * ((stride + (2 ^ 32 - 1)) % 2 ^ 32)) % 2 ^ 32) + lines) % 2 ^ 32), stride := stride, row := 0, out := 0, gone := 0, y := 0, newest := 7, waiting := 0, again := 0 } : PngSteps)

/-- png_says_may_receive() -/
def pngSaysMayReceive (any : Any) (s : State) (now : PngSteps) (n : Nat) : Int :=
  (((decide (((now.out + (2 ^ 32 - now.row)) % 2 ^ 32) ≤ ((now.left + 305) % 2 ^ 32))) && (decide (n ≤ ((((now.left + 305) % 2 ^ 32) + (2 ^ 32 - ((now.out + (2 ^ 32 - now.row)) % 2 ^ 32))) % 2 ^ 32)))).toNat : Int)

/-- png_says_receive() -/
def pngSaysReceive (any : Any) (s : State) (now : PngSteps) (n : Nat) : PngSteps :=
  ({ pass := now.pass, left := now.left, stride := now.stride, row := now.row, out := ((now.out + n) % 2 ^ 32), gone := now.gone, y := now.y, newest := now.newest, waiting := now.waiting, again := now.again } : PngSteps)

/-- png_says_stream() -/
def pngSaysStream (any : Any) (s : State) (stream : Nat) (length : Nat) (data : Int) (fed : Nat) : Nat :=
  ((stream + ((if (data != 0) then length else fed) : Nat)) % 2 ^ 64)

/-- png_says_holds() -/
def pngSaysHolds (any : Any) (s : State) (now : PngSteps) (window : Nat → Nat) (value : Nat) : Int :=
  let «at» : Nat := (((any.pngByte % 2 ^ 32).toNat + (2 ^ 32 - now.gone)) % 2 ^ 32)
  (((decide («at» ≥ now.out)) || ((window «at») == value)).toNat : Int)

/-- png_says_slide() -/
def pngSaysSlide (any : Any) (s : State) (now : PngSteps) : PngSteps :=
  let old : Nat := ((if (decide (now.out < 32768)) then 0 else ((now.out + (2 ^ 32 - 32768)) % 2 ^ 32)) : Nat)
  let n : Nat := ((if (decide (old < now.row)) then old else now.row) : Nat)
  ({ pass := now.pass, left := now.left, stride := now.stride, row := ((now.row + (2 ^ 32 - n)) % 2 ^ 32), out := ((now.out + (2 ^ 32 - n)) % 2 ^ 32), gone := ((now.gone + n) % 2 ^ 32), y := now.y, newest := now.newest, waiting := now.waiting, again := now.again } : PngSteps)

/-- png_says_slot() -/
def pngSaysSlot (any : Any) (s : State) (now : PngSteps) (direct : Int) : Nat :=
  ((if (now.waiting != 0) then ((now.newest + 1) % 2 ^ 32) else ((if (direct != 0) then ((if (now.newest == 0) then 1 else 0) : Nat) else ((1 + (2 ^ 32 - (now.newest % 2))) % 2 ^ 32)) : Nat)) : Nat)

/-- png_says_bytes() -/
def pngSaysBytes (any : Any) (s : State) (now : PngSteps) (n : Nat) : Nat :=
  ((if (n == 2) then ((2 * now.stride) % 2 ^ 32) else now.stride) : Nat)

/-- png_says_may_decode() -/
def pngSaysMayDecode (any : Any) (s : State) (now : PngSteps) (n : Nat) (direct : Int) (ring : Int) : Int :=
  ((((((!(now.again != 0)) && ((n == 1) || ((n == 2) && (direct != 0)))) && (((!(ring != 0)) || (!(now.waiting != 0))) || (decide (((now.newest + n) % 2 ^ 32) < 8)))) && (decide ((pngSaysBytes any s now n) ≤ ((now.out + (2 ^ 32 - now.row)) % 2 ^ 32)))) && (decide ((pngSaysBytes any s now n) ≤ now.left))).toNat : Int)

/-- png_says_decode() -/
def pngSaysDecode (any : Any) (s : State) (now : PngSteps) (n : Nat) (direct : Int) : PngSteps :=
  ({ pass := now.pass, left := ((now.left + (2 ^ 32 - (pngSaysBytes any s now n))) % 2 ^ 32), stride := now.stride, row := ((now.row + (pngSaysBytes any s now n)) % 2 ^ 32), out := now.out, gone := now.gone, y := ((now.y + n) % 2 ^ 32), newest := (((((pngSaysSlot any s now direct) + n) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32), waiting := ((now.waiting + n) % 2 ^ 32), again := now.again } : PngSteps)

/-- png_says_same() -/
def pngSaysSame (any : Any) (s : State) (now : PngSteps) (window : Nat → Nat) : Int :=
  let «at» : Nat := (any.pngPlace % 2 ^ 32).toNat
  let filter : Nat := (window now.row)
  if (!(now.y != 0)) then
    0
  else
    if (filter == 2) then
      (((decide («at» ≥ ((now.stride + (2 ^ 32 - 1)) % 2 ^ 32))) || ((((window ((((now.row + 1) % 2 ^ 32) + «at») % 2 ^ 32)) : Nat) : Int) == 0)).toNat : Int)
    else
      ((((decide (filter ≤ 1)) && (decide (now.row ≥ now.stride))) && ((decide («at» ≥ now.stride)) || ((window ((now.row + «at») % 2 ^ 32)) == (window ((((now.row + (2 ^ 32 - now.stride)) % 2 ^ 32) + «at») % 2 ^ 32))))).toNat : Int)

/-- png_says_may_copy() -/
def pngSaysMayCopy (any : Any) (s : State) (now : PngSteps) (ring : Int) : Int :=
  ((((ring != 0) && (decide (now.stride ≤ ((now.out + (2 ^ 32 - now.row)) % 2 ^ 32)))) && (decide (now.stride ≤ now.left))).toNat : Int)

/-- png_says_copy() -/
def pngSaysCopy (any : Any) (s : State) (now : PngSteps) : PngSteps :=
  ({ pass := now.pass, left := ((now.left + (2 ^ 32 - now.stride)) % 2 ^ 32), stride := now.stride, row := ((now.row + now.stride) % 2 ^ 32), out := now.out, gone := now.gone, y := ((now.y + 1) % 2 ^ 32), newest := now.newest, waiting := now.waiting, again := ((now.again + 1) % 2 ^ 32) } : PngSteps)

/-- png_says_take() -/
def pngSaysTake (any : Any) (s : State) (now : PngSteps) : PngSteps :=
  ({ pass := now.pass, left := now.left, stride := now.stride, row := now.row, out := now.out, gone := now.gone, y := now.y, newest := now.newest, waiting := 0, again := 0 } : PngSteps)

/-- png_says_may_next() -/
def pngSaysMayNext (any : Any) (s : State) (now : PngSteps) (interlaced : Int) : Int :=
  ((((((interlaced != 0) && (!(now.left != 0))) && (!(now.waiting != 0))) && (!(now.again != 0))) && (decide (now.pass < 6))).toNat : Int)

/-- png_says_next() -/
def pngSaysNext (any : Any) (s : State) (now : PngSteps) (w : Nat) (h : Nat) (depth : Int) (step : Int) : PngSteps :=
  let shape : PngPass := (pngSaysPass any s ((now.pass + 1) % 2 ^ 32))
  let columns : Nat := (pngSaysCount any s w shape.column shape.right)
  let lines : Nat := (pngSaysCount any s h shape.row shape.down)
  if ((!(columns != 0)) || (!(lines != 0))) then
    ({ pass := ((now.pass + 1) % 2 ^ 32), left := now.left, stride := now.stride, row := now.row, out := now.out, gone := now.gone, y := now.y, newest := now.newest, waiting := now.waiting, again := now.again } : PngSteps)
  else
    let stride : Nat := (pngSaysStride any s depth step columns)
    ({ pass := ((now.pass + 1) % 2 ^ 32), left := ((((lines * ((stride + (2 ^ 32 - 1)) % 2 ^ 32)) % 2 ^ 32) + lines) % 2 ^ 32), stride := stride, row := now.row, out := now.out, gone := now.gone, y := 0, newest := now.newest, waiting := now.waiting, again := now.again } : PngSteps)

/-- png_says_done() -/
def pngSaysDone (any : Any) (s : State) (now : PngSteps) (ring : Int) (interlaced : Int) : Int :=
  (((decide (now.left < now.stride)) && (((!(ring != 0)) || (now.left != 0)) || (((!(now.waiting != 0)) && (!(now.again != 0))) && ((!(interlaced != 0)) || (now.pass == 6))))).toNat : Int)

end Kotsubu.Spec.Png.Followed
