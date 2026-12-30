/-! # What native/proofs/memory/jpeg-zero-runs.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.ZeroFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_run_passed() -/
def jpegRunPassed (any : Any) (s : State) (skipped : Int) (r : Int) : Int :=
  ((skipped + r) + 1)

/-- jpeg_run_index() -/
def jpegRunIndex (any : Any) (s : State) (passed : Int) : Int :=
  (passed - 1)

/-- jpeg_run_between() -/
def jpegRunBetween (any : Any) (s : State) (k : Int) (first : Int) (passed : Int) (taken : Int) : Int :=
  (((k - first) - (passed - 1)) - taken)

/-- jpeg_run_before() -/
def jpegRunBefore (any : Any) (s : State) (last : Int) (first : Int) (all : Int) : Int :=
  ((last - first) - (all - 1))

/-- jpeg_run_left() -/
def jpegRunLeft (any : Any) (s : State) (all : Int) (taken : Int) : Int :=
  (all - taken)

end Kotsubu.Spec.Jpeg.ZeroFollowed
