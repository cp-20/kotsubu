/-! # What native/proofs/memory/jpeg-waves.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.WavesFollowed

def jpegWaves : Array Nat := #[0, 1, 5, 6, 14, 15, 27, 28, 2, 4, 7, 13, 16, 26, 29, 42, 3, 8, 12, 17, 25, 30, 41, 43, 9, 11, 18, 24, 31, 40, 44, 53, 10, 19, 23, 32, 39, 45, 52, 54, 20, 22, 33, 38, 46, 51, 55, 60, 21, 34, 37, 47, 50, 56, 59, 61, 35, 36, 48, 49, 57, 58, 62, 63]

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_says_level() -/
def jpegSaysLevel (any : Any) (s : State) (wave : Int) : Int :=
  ((jpegWaves[wave.toNat]! : Nat) : Int)

/-- jpeg_says_place() -/
def jpegSaysPlace (any : Any) (s : State) (size : Int) (wave : Int) : Int :=
  ((if ((decide ((wave.tdiv 8) < size)) && (decide ((Int.tmod wave 8) < size))) then (2 * ((size * (Int.tmod wave 8)) + (wave.tdiv 8))) else 0) : Int)

end Kotsubu.Spec.Jpeg.WavesFollowed
