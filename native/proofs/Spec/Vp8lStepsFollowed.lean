/-! # What native/proofs/memory/vp8l-steps.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8l.StepsFollowed

structure Steps where
  «at» : Nat
  w : Nat
  all : Nat
  done : Nat
  x : Nat
  y : Nat
  cacheBits : Int
  part : Int
  color : Nat
  count : Nat
  copied : Nat
  distance : Nat
  wrong : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  steps : Steps
  stepsCache : (Nat → Nat)
  deriving Inhabited

structure Any where

  deriving Inhabited

/-- steps_extra() -/
def stepsExtra (any : Any) (s : State) (number : Nat) : Nat :=
  ((if (decide (number < 4)) then 0 else (((number + (2 ^ 32 - 2)) % 2 ^ 32) >>> 1)) : Nat)

/-- steps_number() -/
def stepsNumber (any : Any) (s : State) (number : Nat) (bits : Nat) : Nat :=
  let extra : Nat := (stepsExtra any s number)
  ((((if (decide (number < 4)) then ((number + 1) % 2 ^ 32) else ((((((2 + (number &&& 1)) % 2 ^ 32) <<< extra) % 2 ^ 32) + 1) % 2 ^ 32)) : Nat) + (bits &&& ((((1 <<< extra) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32))) % 2 ^ 32)

/-- steps_begin() -/
def stepsBegin (any : Any) (s : State) («at» : Nat) (w : Nat) (all : Nat) (cacheBits : Int) : State :=
  let s := { s with steps.«at» := «at» }
  let s := { s with steps.w := w }
  let s := { s with steps.all := all }
  let s := { s with steps.done := 0 }
  let s := { s with steps.x := 0 }
  let s := { s with steps.y := 0 }
  let s := { s with steps.cacheBits := cacheBits }
  let s := { s with steps.part := 0 }
  let s := { s with steps.color := 0 }
  let s := { s with steps.count := 0 }
  let s := { s with steps.copied := 0 }
  let s := { s with steps.distance := 0 }
  let s := { s with steps.wrong := 0 }
  s

/-- steps_push() -/
def stepsPush (any : Any) (s : State) (color : Nat) (there : Nat) : State :=
  let s := if ((color != there) || (decide (s.steps.done ≥ s.steps.all))) then
      let s := { s with steps.wrong := 1 }
      s
    else
      s
  let s := if (s.steps.cacheBits != 0) then
      let s := { s with stepsCache := fun «array index» => if «array index» = ((280 + (((color * 506832829) % 2 ^ 32) >>> (32 - s.steps.cacheBits).toNat)) % 2 ^ 32) then color else s.stepsCache «array index» }
      s
    else
      s
  let s := { s with steps.done := ((s.steps.done + 1) % 2 ^ 32) }
  let s := { s with steps.x := ((s.steps.x + 1) % 2 ^ 32) }
  let s := if (s.steps.x == s.steps.w) then
      let s := { s with steps.x := 0 }
      let s := { s with steps.y := ((s.steps.y + 1) % 2 ^ 32) }
      s
    else
      s
  s

/-- steps_green() -/
def stepsGreen (any : Any) (s : State) (symbol : Nat) (behind : Nat) (there : Nat) : State :=
  let s := if (decide (symbol < 256)) then
      let s := { s with steps.color := ((symbol <<< 8) % 2 ^ 32) }
      let s := { s with steps.part := 1 }
      s
    else
      let s := if (decide (symbol < 280)) then
          let s := { s with steps.count := (stepsNumber any s (symbol % 256) behind) }
          let s := { s with steps.copied := 0 }
          let s := { s with steps.«at» := ((s.steps.«at» + (stepsExtra any s (symbol % 256))) % 2 ^ 32) }
          let s := { s with steps.part := 4 }
          s
        else
          let s := (stepsPush any s (s.stepsCache symbol) there)
          s
      s
  s

/-- steps_distance() -/
def stepsDistance (any : Any) (s : State) (symbol : Nat) (behind : Nat) (near : Nat) : State :=
  let number : Nat := (stepsNumber any s symbol behind)
  let s := { s with steps.distance := ((if (decide (number > 120)) then ((number + (2 ^ 32 - 120)) % 2 ^ 32) else near) : Nat) }
  let s := { s with steps.«at» := ((s.steps.«at» + (stepsExtra any s symbol)) % 2 ^ 32) }
  let s := { s with steps.part := 5 }
  let s := if ((decide (s.steps.distance > s.steps.done)) || (decide (((s.steps.done + s.steps.count) % 2 ^ 32) > s.steps.all))) then
      let s := { s with steps.wrong := 1 }
      s
    else
      s
  s

/-- steps_symbol() -/
def stepsSymbol (any : Any) (s : State) (symbol : Nat) (size : Nat) (behind : Nat) (there : Nat) (near : Nat) : State :=
  let s := { s with steps.«at» := ((s.steps.«at» + size) % 2 ^ 32) }
  let s := if (s.steps.part == 0) then
      let s := (stepsGreen any s symbol behind there)
      s
    else
      let s := if (s.steps.part == 1) then
          let s := { s with steps.color := (s.steps.color ||| ((symbol <<< 16) % 2 ^ 32)) }
          let s := { s with steps.part := 2 }
          s
        else
          let s := if (s.steps.part == 2) then
              let s := { s with steps.color := (s.steps.color ||| symbol) }
              let s := { s with steps.part := 3 }
              s
            else
              let s := if (s.steps.part == 3) then
                  let s := (stepsPush any s (s.steps.color ||| ((symbol <<< 24) % 2 ^ 32)) there)
                  let s := { s with steps.part := 0 }
                  s
                else
                  let s := (stepsDistance any s symbol behind near)
                  s
              s
          s
      s
  s

/-- steps_copy() -/
def stepsCopy (any : Any) (s : State) (source : Nat) (there : Nat) : State :=
  let s := (stepsPush any s source there)
  let s := { s with steps.copied := ((s.steps.copied + 1) % 2 ^ 32) }
  let s := if (s.steps.copied == s.steps.count) then
      let s := { s with steps.part := 0 }
      s
    else
      s
  s

end Kotsubu.Spec.Vp8l.StepsFollowed
