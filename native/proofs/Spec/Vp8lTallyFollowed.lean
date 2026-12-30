/-! # What native/proofs/memory/vp8l-tiles.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8l.TallyFollowed

structure TileTally where
  x : Nat
  all : Nat
  line : Int
  some : Int
  refused : Int
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- tile_group() -/
def tileGroup (any : Any) (s : State) (tile : Nat) (groups : Int) : Int :=
  ((if (decide (tile < (groups % 2 ^ 32).toNat)) then (Int.bmod ((tile : Nat) : Int) (2 ^ 32)) else 0) : Int)

/-- tile_begin() -/
def tileBegin (any : Any) (s : State) (t : TileTally) : TileTally :=
  let t := { t with x := 0 }
  let t := { t with line := 0 }
  let t := { t with some := 0 }
  let t := { t with all := 0 }
  let t := { t with refused := 0 }
  t

/-- tile_take() -/
def tileTake (any : Any) (s : State) (t : TileTally) (across : Nat) (slots : Int) (allowed : Nat) (previous : Int) : TileTally :=
  let next : Int := ((t.x == across).toNat : Int)
  let t := { t with line := (t.line + next) }
  let other : Int := ((previous != t.line).toNat : Int)
  let t := { t with some := (((if (next != 0) then 0 else t.some) : Int) + other) }
  let t := { t with all := ((t.all + (other % 2 ^ 32).toNat) % 2 ^ 32) }
  let t := { t with refused := (((decide (t.some > slots)) || (decide (t.all > allowed))).toNat : Int) }
  let t := { t with x := ((((if (next != 0) then 0 else t.x) : Nat) + 1) % 2 ^ 32) }
  t

end Kotsubu.Spec.Vp8l.TallyFollowed
