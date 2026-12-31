/-! # What native/proofs/memory/jpeg-last.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.LastFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_last_number() -/
def jpegLastNumber (any : Any) (s : State) (i : Int) (start : Int) : Int :=
  ((i - start).tdiv 16)

/-- jpeg_last_length() -/
def jpegLastLength (any : Any) (s : State) (first : Int) («end» : Int) : Int :=
  ((if (decide ((«end» - first) < 16)) then («end» - first) else 16) : Int)

/-- jpeg_last_shift() -/
def jpegLastShift (any : Any) (s : State) (n : Int) (offset : Int) : Int :=
  ((n - 1) - offset)

/-- jpeg_last_distance() -/
def jpegLastDistance (any : Any) (s : State) (prev : Int) (last : Int) (entries : Int) (extra : Int) : Int :=
  (((extra + last) - prev) - entries)

end Kotsubu.Spec.Jpeg.LastFollowed
