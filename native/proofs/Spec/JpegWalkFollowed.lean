/-! # What native/proofs/memory/jpeg-walk.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.WalkFollowed

structure SaidWalk where
  bit : Nat
  sum : (Nat → Nat)
  part : Int
  x : Int
  y : Int
  done : Int
  status : Int
  lost : Int
  deriving Inhabited

structure State where
  saidWalk : SaidWalk
  deriving Inhabited

structure Any where

  deriving Inhabited

/-- jpeg_says_first() -/
def jpegSaysFirst (any : Any) (s : State) : State :=
  let s := { s with saidWalk.bit := 0 }
  let s := { s with saidWalk.sum := fun «array index» => if «array index» = 0 then 0 else s.saidWalk.sum «array index» }
  let s := { s with saidWalk.sum := fun «array index» => if «array index» = 1 then 0 else s.saidWalk.sum «array index» }
  let s := { s with saidWalk.sum := fun «array index» => if «array index» = 2 then 0 else s.saidWalk.sum «array index» }
  let s := { s with saidWalk.sum := fun «array index» => if «array index» = 3 then 0 else s.saidWalk.sum «array index» }
  let s := { s with saidWalk.part := 0 }
  let s := { s with saidWalk.x := 0 }
  let s := { s with saidWalk.y := 0 }
  let s := { s with saidWalk.done := 0 }
  let s := { s with saidWalk.status := 0 }
  let s := { s with saidWalk.lost := 0 }
  s

/-- jpeg_says_next() -/
def jpegSaysNext (any : Any) (s : State) (parts : Int) (component : Nat) («end» : Nat) (change : Int) : State :=
  if (s.saidWalk.status == 1) then
    s
  else
    let s := { s with saidWalk.bit := «end» }
    let s := { s with saidWalk.sum := fun «array index» => if «array index» = (component &&& 3) then (((s.saidWalk.sum (component &&& 3)) + (change % 2 ^ 32).toNat) % 2 ^ 32) else s.saidWalk.sum «array index» }
    let s := { s with saidWalk.part := (s.saidWalk.part + 1) }
    if (decide (s.saidWalk.part < parts)) then
      s
    else
      let s := { s with saidWalk.part := 0 }
      let s := { s with saidWalk.x := (s.saidWalk.x + 1) }
      let s := { s with saidWalk.done := (s.saidWalk.done + 1) }
      s

/-- jpeg_says_row_end() -/
def jpegSaysRowEnd (any : Any) (s : State) (across : Int) : State :=
  if (s.saidWalk.status == 1) then
    s
  else
    let s := { s with saidWalk.x := 0 }
    let s := { s with saidWalk.y := (s.saidWalk.y + 1) }
    s

/-- jpeg_says_restart() -/
def jpegSaysRestart (any : Any) (s : State) (interval : Int) (first : Nat) : State :=
  if (s.saidWalk.status == 1) then
    s
  else
    let s := { s with saidWalk.bit := first }
    let s := { s with saidWalk.sum := fun «array index» => if «array index» = 0 then 0 else s.saidWalk.sum «array index» }
    let s := { s with saidWalk.sum := fun «array index» => if «array index» = 1 then 0 else s.saidWalk.sum «array index» }
    let s := { s with saidWalk.sum := fun «array index» => if «array index» = 2 then 0 else s.saidWalk.sum «array index» }
    let s := { s with saidWalk.sum := fun «array index» => if «array index» = 3 then 0 else s.saidWalk.sum «array index» }
    let s := { s with saidWalk.done := 0 }
    s

end Kotsubu.Spec.Jpeg.WalkFollowed
