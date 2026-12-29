/-! # What native/proofs/memory/jpeg-tables.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.TablesFollowed

structure SaidDqt where
  «at» : Nat
  known : Int
  step : Int
  begun : Int
  kept : Int
  first : Int
  low : Int
  wrong : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  saidDqt : SaidDqt
  deriving Inhabited

structure Any where
  steps : Int
  level : Int
  component : Int
  deriving Inhabited

/-- jpeg_says_tables() -/
def jpegSaysTables (any : Any) (s : State) : State :=
  let s := { s with saidDqt.«at» := 0 }
  s

/-- jpeg_says_table() -/
def jpegSaysTable (any : Any) (s : State) (data : Nat → Nat) (n : Nat) : State :=
  if (s.saidDqt.wrong != 0) then
    s
  else
    let size : Nat := (((((data s.saidDqt.«at») : Nat) : Int) >>> 4) % 2 ^ 32).toNat
    let number : Nat := ((Int.bmod (((((((data s.saidDqt.«at») : Nat) : Int) % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat
    let «from» : Nat := ((s.saidDqt.«at» + 1) % 2 ^ 32)
    let left : Nat := ((n + (2 ^ 32 - «from»)) % 2 ^ 32)
    if (((decide (size > 1)) || (decide (number > 3))) || (decide (left < (((if (size != 0) then 128 else 64) : Int) % 2 ^ 32).toNat))) then
      let s := { s with saidDqt.wrong := 1 }
      s
    else
      let s := if ((number == (any.steps % 2 ^ 32).toNat) && (decide ((any.level % 2 ^ 32).toNat < 64))) then
          let s := { s with saidDqt.known := 1 }
          let s := { s with saidDqt.step := ((if (size != 0) then (((((data ((«from» + ((2 * (any.level % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32)) : Nat) : Int) * 256) + (((data ((((«from» + ((2 * (any.level % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 1) % 2 ^ 32)) : Nat) : Int)) else (((data ((«from» + (any.level % 2 ^ 32).toNat) % 2 ^ 32)) : Nat) : Int)) : Int) }
          s
        else
          s
      let s := { s with saidDqt.«at» := ((«from» + (((if (size != 0) then 128 else 64) : Int) % 2 ^ 32).toNat) % 2 ^ 32) }
      s

/-- jpeg_says_frame() -/
def jpegSaysFrame (any : Any) (s : State) : State :=
  let s := { s with saidDqt.begun := 0 }
  let s := { s with saidDqt.low := (-1) }
  let s := { s with saidDqt.first := s.saidDqt.low }
  s

/-- jpeg_says_component() -/
def jpegSaysComponent (any : Any) (s : State) (component : Int) (table : Int) (first : Int) (last : Int) (high : Int) (low : Int) : State :=
  if ((s.saidDqt.wrong != 0) || (component != any.component)) then
    s
  else
    if (table == any.steps) then
      if ((!(s.saidDqt.known != 0)) || ((s.saidDqt.begun != 0) && (s.saidDqt.kept != s.saidDqt.step))) then
        let s := { s with saidDqt.wrong := 1 }
        s
      else
        let s := { s with saidDqt.kept := s.saidDqt.step }
        let s := { s with saidDqt.begun := 1 }
        if ((first != 0) && (decide (s.saidDqt.first < 0))) then
          let s := { s with saidDqt.wrong := 1 }
          s
        else
          if ((decide (first ≤ any.level)) && (decide (any.level ≤ last))) then
            if (s.saidDqt.low != ((if (high != 0) then high else (-1)) : Int)) then
              let s := { s with saidDqt.wrong := 1 }
              s
            else
              let s := { s with saidDqt.low := low }
              let s := if (!(first != 0)) then
                  let s := { s with saidDqt.first := low }
                  s
                else
                  s
              s
          else
            let s := if (!(first != 0)) then
                let s := { s with saidDqt.first := low }
                s
              else
                s
            s
    else
      let s := { s with saidDqt.begun := 1 }
      if ((first != 0) && (decide (s.saidDqt.first < 0))) then
        let s := { s with saidDqt.wrong := 1 }
        s
      else
        if ((decide (first ≤ any.level)) && (decide (any.level ≤ last))) then
          if (s.saidDqt.low != ((if (high != 0) then high else (-1)) : Int)) then
            let s := { s with saidDqt.wrong := 1 }
            s
          else
            let s := { s with saidDqt.low := low }
            let s := if (!(first != 0)) then
                let s := { s with saidDqt.first := low }
                s
              else
                s
            s
        else
          let s := if (!(first != 0)) then
              let s := { s with saidDqt.first := low }
              s
            else
              s
          s

/-- jpeg_says_file() -/
def jpegSaysFile (any : Any) (s : State) : State :=
  let s := { s with saidDqt.«at» := 0 }
  let s := { s with saidDqt.wrong := 0 }
  let s := { s with saidDqt.kept := s.saidDqt.wrong }
  let s := { s with saidDqt.begun := s.saidDqt.kept }
  let s := { s with saidDqt.step := s.saidDqt.begun }
  let s := { s with saidDqt.known := s.saidDqt.step }
  let s := { s with saidDqt.low := (-1) }
  let s := { s with saidDqt.first := s.saidDqt.low }
  s

/-- jpeg_says_again() -/
def jpegSaysAgain (any : Any) (s : State) (known : Int) (step : Int) : State :=
  let s := (jpegSaysFile any s)
  let s := { s with saidDqt.known := known }
  let s := { s with saidDqt.step := step }
  s

end Kotsubu.Spec.Jpeg.TablesFollowed
