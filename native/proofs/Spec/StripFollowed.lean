/-! # What native/proofs/memory/strip-place.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Strip.Followed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- strip_column() -/
def stripColumn (any : Any) (s : State) (x : Int) (y : Int) (w : Int) (h : Int) (o : Int) : Int :=
  ((if (decide (o ≥ 5)) then ((if ((((o == 3) || (o == 4)) || (o == 6)) || (o == 7)) then ((h - 1) - y) else y) : Int) else ((if ((((o == 2) || (o == 3)) || (o == 7)) || (o == 8)) then ((w - 1) - x) else x) : Int)) : Int)

/-- strip_row() -/
def stripRow (any : Any) (s : State) (x : Int) (y : Int) (w : Int) (h : Int) (o : Int) : Int :=
  ((if (decide (o ≥ 5)) then ((if ((((o == 2) || (o == 3)) || (o == 7)) || (o == 8)) then ((w - 1) - x) else x) : Int) else ((if ((((o == 3) || (o == 4)) || (o == 6)) || (o == 7)) then ((h - 1) - y) else y) : Int)) : Int)

/-- strip_width() -/
def stripWidth (any : Any) (s : State) (w : Int) (h : Int) (o : Int) : Int :=
  ((if (decide (o ≥ 5)) then h else w) : Int)

/-- strip_height() -/
def stripHeight (any : Any) (s : State) (w : Int) (h : Int) (o : Int) : Int :=
  ((if (decide (o ≥ 5)) then w else h) : Int)

end Kotsubu.Spec.Strip.Followed
