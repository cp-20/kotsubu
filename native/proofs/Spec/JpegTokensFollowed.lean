/-! # What native/proofs/memory/jpeg-tokens.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.TokensFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_token_zeros() -/
def jpegTokenZeros (any : Any) (s : State) (runs : Int) (tail : Int) : Int :=
  ((16 * runs) + tail)

/-- jpeg_token_field() -/
def jpegTokenField (any : Any) (s : State) (first : Int) (power : Int) (last : Int) : Int :=
  ((first * power) + last)

/-- jpeg_token_sign() -/
def jpegTokenSign (any : Any) (s : State) (field : Int) (ceiling : Int) : Int :=
  ((if (decide ((2 * field) < ceiling)) then ((field + 1) - ceiling) else field) : Int)

end Kotsubu.Spec.Jpeg.TokensFollowed
