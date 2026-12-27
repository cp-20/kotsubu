/-! # What native/proofs/memory/vp8-samples.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.SidesFollowed

structure SaidAround where
  x : Int
  y : Int
  above : Int
  «end» : Int
  left : Int
  corner : Int
  deriving Repr, DecidableEq, Inhabited

structure SaidDrawn where
  below : Int
  «end» : Int
  right : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  saidAround : SaidAround
  saidPlaced : Nat
  saidDrawn : SaidDrawn
  deriving Inhabited

structure Any where
  column : Int
  deriving Inhabited

/-- vp8_says_picture() -/
def vp8SaysPicture (any : Any) (s : State) : State :=
  let s := { s with saidAround.y := 0 }
  let s := { s with saidAround.x := s.saidAround.y }
  let s := { s with saidAround.«end» := 127 }
  let s := { s with saidAround.above := s.saidAround.«end» }
  s

/-- vp8_says_around_row() -/
def vp8SaysAroundRow (any : Any) (s : State) (across : Int) : State :=
  let s := { s with saidAround.x := 0 }
  let s := { s with saidPlaced := 0 }
  let s := { s with saidAround.left := 129 }
  let s := { s with saidAround.corner := ((if (s.saidAround.y != 0) then 129 else 127) : Int) }
  let s := if ((any.column == across) && (s.saidAround.y != 0)) then
      let s := { s with saidAround.above := s.saidAround.«end» }
      s
    else
      s
  s

/-- vp8_says_around_next() -/
def vp8SaysAroundNext (any : Any) (s : State) (across : Int) : State :=
  let s := { s with saidAround.corner := s.saidAround.«end» }
  let s := if (s.saidAround.x == any.column) then
      let s := { s with saidAround.above := s.saidDrawn.below }
      s
    else
      s
  let s := if (s.saidAround.x == ((if (any.column == across) then (across - 1) else any.column) : Int)) then
      let s := { s with saidAround.«end» := s.saidDrawn.«end» }
      s
    else
      s
  let s := { s with saidAround.left := s.saidDrawn.right }
  let s := { s with saidAround.x := (s.saidAround.x + 1) }
  s

/-- vp8_says_around_end() -/
def vp8SaysAroundEnd (any : Any) (s : State) (across : Int) : State :=
  let s := { s with saidAround.y := (s.saidAround.y + 1) }
  s

end Kotsubu.Spec.Vp8.SidesFollowed
